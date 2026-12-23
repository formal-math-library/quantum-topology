/-
Tests for the generalised Alexander polynomial and for Sawollek's polynomial.
-/
import Canon.Virtual.GeneralizedAlexander
import Canon.Virtual.SupportingGenus.Sanity
import Canon.Lemmas.FurtherTheory.SawollekFreeComponent
import Canon.Lemmas.Virtual.Alexander.Sawollek
import Canon.Lemmas.Virtual.DiagramExamples
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Data.ZMod.Basic

/-!
# Tests: the generalised Alexander polynomial
-/

namespace Virtual.GeneralizedAlexanderSanity

open Witnesses OrientedDiagram

variable {R : Type} [CommRing R]

/-! ### The ring and evaluations -/

/-- The ring map that sends `s` and `t` to the units `s` and `t` of a ring. -/
noncomputable def evalAt (s t : Rˣ) : AlexanderRing →+* R :=
  (AddMonoidAlgebra.lift ℤ R (ℤ × ℤ)
    { toFun := fun z => ((s ^ (Multiplicative.toAdd z).1 * t ^ (Multiplicative.toAdd z).2 : Rˣ) : R)
      map_one' := by simp
      map_mul' := fun a b => by
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add, Units.val_mul]
        ring }).toRingHom

theorem evalAt_single (s t : Rˣ) (i j a : ℤ) :
    evalAt s t (AddMonoidAlgebra.single (i, j) a) = a * ((s ^ i * t ^ j : Rˣ) : R) := by
  simp [evalAt, AddMonoidAlgebra.lift_single]

theorem sUnit_eq : ((sUnit : AlexanderRingˣ) : AlexanderRing) = AddMonoidAlgebra.single (1, 0) 1 :=
  rfl

theorem tUnit_eq : ((tUnit : AlexanderRingˣ) : AlexanderRing) = AddMonoidAlgebra.single (0, 1) 1 :=
  rfl

theorem evalAt_sUnit (s t : Rˣ) : evalAt s t sUnit = (s : R) := by
  simp [sUnit_eq, evalAt_single]

theorem evalAt_tUnit (s t : Rˣ) : evalAt s t tUnit = (t : R) := by
  simp [tUnit_eq, evalAt_single]

theorem map_evalAt (s t : Rˣ) :
    Units.map (evalAt s t : AlexanderRing →* R) sUnit = s ∧
      Units.map (evalAt s t : AlexanderRing →* R) tUnit = t :=
  ⟨Units.ext (evalAt_sUnit s t), Units.ext (evalAt_tUnit s t)⟩

/-- `s` and `t` are independent and commute: `s t = t s` is the monomial at `(1, 1)`. -/
theorem s_mul_t :
    (sUnit * tUnit : AlexanderRingˣ).val = AddMonoidAlgebra.single (1, 1) 1 ∧
      (tUnit * sUnit : AlexanderRingˣ) = sUnit * tUnit ∧ sUnit ≠ tUnit := by
  refine ⟨by simp [sUnit_eq, tUnit_eq, AddMonoidAlgebra.single_mul_single], mul_comm _ _,
    fun h => ?_⟩
  have h' := congrArg (fun u : AlexanderRingˣ => evalAt (R := ℤ) (-1) 1 u) h
  simp [evalAt_sUnit, evalAt_tUnit] at h'

/-- The coefficients are integers: `2` is no unit. -/
theorem not_isUnit_two : ¬ IsUnit (2 : AlexanderRing) := fun h => by
  have h' := h.map (evalAt (1 : ℤˣ) 1)
  rw [map_ofNat, Int.isUnit_iff] at h'
  omega

/-! ### Components without classical crossings -/

theorem numCrossingFreeComponents_examples :
    (circles 2).numCrossingFreeComponents = 2 ∧ bigonVirtual.numCrossingFreeComponents = 2 ∧
      kinkVirtual.numCrossingFreeComponents = 1 ∧
      kinkPositive.numCrossingFreeComponents = 0 ∧ virtualHopf.numCrossingFreeComponents = 0 ∧
      virtualTrefoil.numCrossingFreeComponents = 0 ∧
      virtuallyCurledTrefoil.numCrossingFreeComponents = 0 := by
  decide +kernel

/-- Virtual crossings on the classical components create no component without classical
crossings, and a component that crosses only virtually is counted. -/
theorem numCrossingFreeComponents_virtual_crossings :
    crossedVirtualTrefoil.numCrossingFreeComponents = 0 ∧
      virtualTriangleBefore.numCrossingFreeComponents = 2 ∧
      detour.numCrossingFreeComponents = 1 := by
  decide +kernel

theorem numCrossingFreeComponents_circles (m : ℕ) :
    (circles m).numCrossingFreeComponents = m := rfl

/-! ### The matrices of examples -/

/-- The passages of the virtual trefoil, over before under. -/
def trefoilIndex : Fin 4 ≃ virtualTrefoil.Passage where
  toFun := ![(⟨⟨0, by decide⟩, by decide⟩, true), (⟨⟨0, by decide⟩, by decide⟩, false),
    (⟨⟨1, by decide⟩, by decide⟩, true), (⟨⟨1, by decide⟩, by decide⟩, false)]
  invFun p := ⟨2 * p.1.1.val + (if p.2 then 0 else 1), by revert p; decide +kernel⟩
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The passages of the virtual Hopf link. -/
def hopfIndex : Fin 2 ≃ virtualHopf.Passage where
  toFun := ![(⟨⟨0, by decide⟩, by decide⟩, true), (⟨⟨0, by decide⟩, by decide⟩, false)]
  invFun p := ⟨if p.2 then 0 else 1, by revert p; decide +kernel⟩
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The passages of the Hopf link. -/
def classicalHopfIndex : Fin 4 ≃ hopf.Passage where
  toFun := ![(⟨⟨0, by decide⟩, by decide⟩, true), (⟨⟨0, by decide⟩, by decide⟩, false),
    (⟨⟨1, by decide⟩, by decide⟩, true), (⟨⟨1, by decide⟩, by decide⟩, false)]
  invFun p := ⟨2 * p.1.1.val + (if p.2 then 0 else 1), by revert p; decide +kernel⟩
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The passages of the virtual trefoil with two more virtual crossings. -/
def crossedIndex : Fin 4 ≃ crossedVirtualTrefoil.Passage where
  toFun := ![(⟨⟨0, by decide⟩, by decide⟩, true), (⟨⟨0, by decide⟩, by decide⟩, false),
    (⟨⟨1, by decide⟩, by decide⟩, true), (⟨⟨1, by decide⟩, by decide⟩, false)]
  invFun p := ⟨2 * p.1.1.val + (if p.2 then 0 else 1), by revert p; decide +kernel⟩
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The passages of the renumbered virtual trefoil. -/
def relabelledIndex : Fin 4 ≃ virtualTrefoilRelabelled.Passage where
  toFun := ![(⟨⟨1, by decide⟩, by decide⟩, true), (⟨⟨1, by decide⟩, by decide⟩, false),
    (⟨⟨2, by decide⟩, by decide⟩, true), (⟨⟨2, by decide⟩, by decide⟩, false)]
  invFun p := ⟨2 * (p.1.1.val - 1) + (if p.2 then 0 else 1), by revert p; decide +kernel⟩
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The passages of a circle with a positive curl. -/
def positiveKinkIndex : Fin 2 ≃ kinkPositive.Passage where
  toFun := ![(⟨⟨0, by decide⟩, by decide⟩, true), (⟨⟨0, by decide⟩, by decide⟩, false)]
  invFun p := ⟨if p.2 then 0 else 1, by revert p; decide +kernel⟩
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The passages of a circle with a negative curl. -/
def negativeKinkIndex : Fin 2 ≃ kinkNegative.Passage where
  toFun := ![(⟨⟨0, by decide⟩, by decide⟩, true), (⟨⟨0, by decide⟩, by decide⟩, false)]
  invFun p := ⟨if p.2 then 0 else 1, by revert p; decide +kernel⟩
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The printed `M - P` of the virtual trefoil as the rows of the relations, both
crossings positive: the block `(1/t, 1 - 1/(st); 0, 1/s)`,
written over before under. -/
theorem relationMatrix_virtualTrefoil (s t : Rˣ) :
    (virtualTrefoil.relationMatrix s t).submatrix trefoilIndex (fun j => Sum.inl (trefoilIndex j)) =
      !![((s⁻¹ : Rˣ) : R), 0, 0, -1; 1 - (((s * t)⁻¹ : Rˣ) : R), ((t⁻¹ : Rˣ) : R), -1, 0;
        -1, 0, ((s⁻¹ : Rˣ) : R), 0; 0, -1, 1 - (((s * t)⁻¹ : Rˣ) : R), ((t⁻¹ : Rˣ) : R)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp +decide [relationMatrix, trefoilIndex]

/-- The printed `M - P` of the virtual trefoil, both crossings positive, over before under: two
blocks `M₊` and the cycle of successors `0 → 3 → 1 → 2 → 0`. -/
theorem squareMatrix_virtualTrefoil (s t : Rˣ) :
    (virtualTrefoil.squareMatrix s t).submatrix trefoilIndex trefoilIndex =
      !![((s⁻¹ : Rˣ) : R), 0, 0, -1; 1 - (((s * t)⁻¹ : Rˣ) : R), ((t⁻¹ : Rˣ) : R), -1, 0;
        -1, 0, ((s⁻¹ : Rˣ) : R), 0; 0, -1, 1 - (((s * t)⁻¹ : Rˣ) : R), ((t⁻¹ : Rˣ) : R)] :=
  relationMatrix_virtualTrefoil s t

/-- The rows of the relations of the virtual Hopf link: the block `(s, 0; 1 - st, t)`
of a negative crossing, each component its own successor. -/
theorem relationMatrix_virtualHopf (s t : Rˣ) :
    (virtualHopf.relationMatrix s t).submatrix hopfIndex (fun j => Sum.inl (hopfIndex j)) =
      !![(s : R) - 1, 0; 1 - (s : R) * t, (t : R) - 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp +decide [relationMatrix, hopfIndex]

/-- The printed `M - P` of the virtual Hopf link: one block `M₋`, each component its own
successor. -/
theorem squareMatrix_virtualHopf (s t : Rˣ) :
    (virtualHopf.squareMatrix s t).submatrix hopfIndex hopfIndex =
      !![(s : R) - 1, 0; 1 - (s : R) * t, (t : R) - 1] :=
  relationMatrix_virtualHopf s t

/-- At `s = 1` every row of `M - P` adds up to zero: the over arcs pass on unchanged and the two
coefficients of an under arc add up to one. -/
theorem relationMatrix_row_sum (X : OrientedDiagram) (t : Rˣ) (u : X.Passage)
    (h : ∃! v, X.JoinedTo u v) : ∑ v, X.relationMatrix 1 t u (Sum.inl v) = 0 := by
  obtain ⟨w, hw, huniq⟩ := h
  have hj : ∀ v, X.JoinedTo u v ↔ v = w := fun v => ⟨huniq v, fun e => e ▸ hw⟩
  simp only [relationMatrix, hj, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, Fintype.sum_prod_type, Fintype.sum_bool]
  obtain ⟨c, b⟩ := u
  rw [Finset.sum_eq_single c (fun d _ hd => by simp [Ne.symm hd]) (by simp)]
  simp only [if_true]
  cases b <;> split_ifs <;> simp

theorem det_virtualTrefoil (s t : Rˣ) :
    (virtualTrefoil.squareMatrix s t).det =
      -(1 - ((t⁻¹ : Rˣ) : R) - (s⁻¹ : Rˣ) + (s⁻¹ : Rˣ) * ((t⁻¹ : Rˣ) : R) ^ 2 +
        ((s⁻¹ : Rˣ) : R) ^ 2 * (t⁻¹ : Rˣ) - ((s⁻¹ : Rˣ) : R) ^ 2 * ((t⁻¹ : Rˣ) : R) ^ 2) := by
  rw [← Matrix.det_submatrix_equiv_self trefoilIndex, squareMatrix_virtualTrefoil]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- Diagrams with the same signs and the same semi-arcs have one determinant. -/
theorem det_eq_of_sameSemiArcs {X Y : OrientedDiagram} (e : X.Passage ≃ Y.Passage)
    (hpair : ∀ p b, e (p.1, b) = ((e p).1, b))
    (hsign : ∀ p : X.Passage,
      Y.code.sign Y.orientation (e p).1.1 = X.code.sign X.orientation p.1.1)
    (hjoin : ∀ q p, Y.JoinedTo (e q) (e p) ↔ X.JoinedTo q p) (s t : Rˣ) :
    (Y.squareMatrix s t).det = (X.squareMatrix s t).det := by
  rw [← Matrix.det_submatrix_equiv_self e (Y.squareMatrix s t)]
  congr 1
  ext p q
  have h2 : (e p).2 = p.2 := congrArg Prod.snd (hpair p p.2)
  have h1 : (e p).1 = (e q).1 ↔ p.1 = q.1 := by
    constructor <;> intro h
    · have : e (p.1, q.2) = e q := by
        rw [hpair, h, ← congrArg Prod.snd (hpair q q.2)]
      have h4 := congrArg Prod.fst (e.injective this)
      exact h4
    · rw [← congrArg Prod.fst (hpair p q.2), h]
  have h3 : (e q).2 = q.2 := congrArg Prod.snd (hpair q q.2)
  simp only [squareMatrix, relationMatrix, Matrix.submatrix_apply, id_eq, hsign, h1, h2, h3,
    hjoin]

theorem det_crossedVirtualTrefoil (s t : Rˣ) :
    (crossedVirtualTrefoil.squareMatrix s t).det =
      (virtualTrefoil.squareMatrix s t).det := by
  exact det_eq_of_sameSemiArcs (trefoilIndex.symm.trans crossedIndex) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) s t

theorem det_virtualTrefoilRelabelled (s t : Rˣ) :
    (virtualTrefoilRelabelled.squareMatrix s t).det =
      (virtualTrefoil.squareMatrix s t).det := by
  exact det_eq_of_sameSemiArcs (trefoilIndex.symm.trans relabelledIndex) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) s t

theorem det_virtualHopf (s t : Rˣ) :
    (virtualHopf.squareMatrix s t).det = 1 - (t : R) - s + s * t := by
  rw [← Matrix.det_submatrix_equiv_self hopfIndex, squareMatrix_virtualHopf]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

theorem det_hopf (s t : Rˣ) : (hopf.squareMatrix s t).det = 0 := by
  have h : (hopf.squareMatrix s t).submatrix classicalHopfIndex classicalHopfIndex =
      !![((s⁻¹ : Rˣ) : R), 0, 0, -1; 1 - (((s * t)⁻¹ : Rˣ) : R), ((t⁻¹ : Rˣ) : R), -1, 0;
        0, -1, ((s⁻¹ : Rˣ) : R), 0; -1, 0, 1 - (((s * t)⁻¹ : Rˣ) : R), ((t⁻¹ : Rˣ) : R)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp +decide [squareMatrix, relationMatrix, classicalHopfIndex]
  rw [← Matrix.det_submatrix_equiv_self classicalHopfIndex, h]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

theorem det_kinks (s t : Rˣ) :
    (kinkPositive.squareMatrix s t).det = 0 ∧ (kinkNegative.squareMatrix s t).det = 0 := by
  constructor
  · rw [← Matrix.det_submatrix_equiv_self positiveKinkIndex, Matrix.det_fin_two]
    simp +decide [squareMatrix, relationMatrix, positiveKinkIndex]
    ring
  · rw [← Matrix.det_submatrix_equiv_self negativeKinkIndex, Matrix.det_fin_two]
    simp +decide [squareMatrix, relationMatrix, negativeKinkIndex]

/-! ### The two polynomials -/

/-- A ring homomorphism takes the polynomial at `s`, `t` to the polynomial at their images. -/
theorem map_generalizedAlexanderPolynomial {S : Type} [CommRing S] (f : R →+* S)
    (X : OrientedDiagram) (s t : Rˣ) :
    f (X.generalizedAlexanderPolynomial s t) =
      X.generalizedAlexanderPolynomial (Units.map (f : R →* S) s) (Units.map (f : R →* S) t) := by
  unfold generalizedAlexanderPolynomial
  split_ifs
  · rw [RingHom.map_det]
    congr 1
    ext p q
    rcases p with ⟨c, _ | _⟩ <;> rcases q with ⟨d, _ | _⟩ <;>
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, squareMatrix, relationMatrix,
        Matrix.submatrix_apply, id_eq] <;>
      split_ifs <;> simp
  · exact map_zero f

theorem generalizedAlexanderPolynomial_virtualTrefoil (s t : Rˣ) :
    virtualTrefoil.generalizedAlexanderPolynomial s t =
      -(1 - ((t⁻¹ : Rˣ) : R) - (s⁻¹ : Rˣ) + (s⁻¹ : Rˣ) * ((t⁻¹ : Rˣ) : R) ^ 2 +
        ((s⁻¹ : Rˣ) : R) ^ 2 * (t⁻¹ : Rˣ) - ((s⁻¹ : Rˣ) : R) ^ 2 * ((t⁻¹ : Rˣ) : R) ^ 2) := by
  rw [generalizedAlexanderPolynomial, if_pos numCrossingFreeComponents_examples.2.2.2.2.2.1,
    det_virtualTrefoil]

theorem generalizedAlexanderPolynomial_virtualHopf (s t : Rˣ) :
    virtualHopf.generalizedAlexanderPolynomial s t = (1 - (s : R)) * (1 - (t : R)) := by
  rw [generalizedAlexanderPolynomial, if_pos numCrossingFreeComponents_examples.2.2.2.2.1,
    det_virtualHopf]
  ring

/-- Two numerical values, `s = 2` and `t = 3` in the field with seven elements. -/
theorem generalizedAlexanderPolynomial_values :
    virtualHopf.generalizedAlexanderPolynomial (⟨2, 4, by decide, by decide⟩ : (ZMod 7)ˣ)
        ⟨3, 5, by decide, by decide⟩ = 2 ∧
      virtualTrefoil.generalizedAlexanderPolynomial (⟨2, 4, by decide, by decide⟩ : (ZMod 7)ˣ)
        ⟨3, 5, by decide, by decide⟩ =
          -(1 - 5 - 4 + 4 * 5 ^ 2 + 4 ^ 2 * 5 - 4 ^ 2 * 5 ^ 2) := by
  decide +kernel

/-- Neither polynomial is zero or a unit: at `s = t = 2` in `ℚ` they are not zero, and at
`s = t = 1` they vanish. -/
theorem generalizedAlexanderPolynomial_ne_zero :
    virtualTrefoil.generalizedAlexanderPolynomial sUnit tUnit ≠ 0 ∧
      virtualHopf.generalizedAlexanderPolynomial sUnit tUnit ≠ 0 ∧
      ¬ IsUnit (virtualHopf.generalizedAlexanderPolynomial sUnit tUnit) := by
  let two : ℚˣ := Units.mk0 2 two_ne_zero
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h' := congrArg (evalAt two two) h
    rw [map_generalizedAlexanderPolynomial, (map_evalAt two two).1, (map_evalAt two two).2,
      generalizedAlexanderPolynomial_virtualTrefoil, map_zero] at h'
    simp [two] at h'
    norm_num at h'
  · have h' := congrArg (evalAt two two) h
    rw [map_generalizedAlexanderPolynomial, (map_evalAt two two).1, (map_evalAt two two).2,
      generalizedAlexanderPolynomial_virtualHopf, map_zero] at h'
    simp [two] at h'
    norm_num at h'
  · have h' := h.map (evalAt (1 : ℤˣ) 1)
    rw [map_generalizedAlexanderPolynomial, (map_evalAt 1 1).1, (map_evalAt 1 1).2,
      generalizedAlexanderPolynomial_virtualHopf] at h'
    simp at h'

/-- The polynomial vanishes on the classical diagrams of the Hopf link and of the circle with a
curl, and whenever a component meets no classical crossing. -/
theorem generalizedAlexanderPolynomial_classical (s t : Rˣ) :
    hopf.generalizedAlexanderPolynomial s t = 0 ∧
      kinkPositive.generalizedAlexanderPolynomial s t = 0 ∧
      kinkNegative.generalizedAlexanderPolynomial s t = 0 ∧
      (circles 1).generalizedAlexanderPolynomial s t = 0 ∧
      bigonVirtual.generalizedAlexanderPolynomial s t = 0 ∧
      kinkVirtual.generalizedAlexanderPolynomial s t = 0 := by
  refine ⟨?_, ?_, ?_, if_neg (by decide +kernel), if_neg (by decide +kernel),
    if_neg (by decide +kernel)⟩ <;>
    rw [generalizedAlexanderPolynomial, if_pos (by decide +kernel)]
  · exact det_hopf _ _
  · exact (det_kinks _ _).1
  · exact (det_kinks _ _).2

/-- A virtual Hopf link next to a circle without crossings. -/
def virtualHopfWithCircle : OrientedDiagram where
  code := { virtualHopf.code with loops := 1 }
  isVirtual := virtualHopf.isVirtual
  oddOver_of_isVirtual := virtualHopf.oddOver_of_isVirtual
  orientation := ⟨virtualHopf.orientation.out, virtualHopf.orientation.out_edge,
    virtualHopf.orientation.out_opp, fun _ => true⟩

/-- A split circle kills both polynomials. -/
theorem polynomials_withCircle (x y : Rˣ) :
    virtualHopfWithCircle.numCrossingFreeComponents = 1 ∧
      virtualHopfWithCircle.generalizedAlexanderPolynomial x y = 0 ∧
      virtualHopfWithCircle.sawollekPolynomial x y = 0 :=
  ⟨by decide +kernel, if_neg (by decide +kernel), if_neg (by decide +kernel)⟩

/-- Renumbering and two further virtual crossings do not change it. -/
theorem generalizedAlexanderPolynomial_moves (s t : Rˣ) :
    crossedVirtualTrefoil.generalizedAlexanderPolynomial s t =
        virtualTrefoil.generalizedAlexanderPolynomial s t ∧
      virtualTrefoilRelabelled.generalizedAlexanderPolynomial s t =
        virtualTrefoil.generalizedAlexanderPolynomial s t := by
  constructor <;>
    rw [generalizedAlexanderPolynomial, generalizedAlexanderPolynomial,
      if_pos (by decide +kernel), if_pos (by decide +kernel)]
  · exact det_crossedVirtualTrefoil _ _
  · exact det_virtualTrefoilRelabelled _ _

/-- The matrix printed for the virtual trefoil, left before right. -/
theorem sawollekMatrix_virtualTrefoil (x y : Rˣ) :
    (virtualTrefoil.blockMatrix x y - virtualTrefoil.joinMatrix).submatrix trefoilIndex
        trefoilIndex =
      !![1 - (x : R), -(y : R), 0, -1; -((x : R) * (y⁻¹ : Rˣ)), 0, -1, 0;
        -1, 0, 1 - (x : R), -(y : R); 0, -1, -((x : R) * (y⁻¹ : Rˣ)), 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp +decide [blockMatrix, joinMatrix, trefoilIndex]

/-- The value printed for the virtual trefoil. -/
theorem sawollekPolynomial_virtualTrefoil (x y : Rˣ) :
    virtualTrefoil.sawollekPolynomial x y =
      (x : R) ^ 2 + (x : R) ^ 2 * (y⁻¹ : Rˣ) + x * y - x * (y⁻¹ : Rˣ) - y - 1 := by
  have hw : virtualTrefoil.writhe = 2 := by decide +kernel
  rw [sawollekPolynomial, if_pos (by decide +kernel), hw,
    ← Matrix.det_submatrix_equiv_self trefoilIndex, sawollekMatrix_virtualTrefoil]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  linear_combination (x : R) ^ 2 * ((y : R) * (y⁻¹ : Rˣ) + 1) * (Units.mul_inv y)

/-- Left and right are those of the crossing turned so that both strands run down: at the upward
crossing of the virtual Hopf link the left ends are the darts to the upper and lower right. -/
theorem halfEdge_virtualHopf :
    virtualHopf.halfEdge ⟨0, by decide⟩ true true = (⟨0, by decide⟩, 0) ∧
      virtualHopf.halfEdge ⟨0, by decide⟩ false true = (⟨0, by decide⟩, 3) ∧
      virtualHopf.halfEdge ⟨0, by decide⟩ true false = (⟨0, by decide⟩, 1) ∧
      virtualHopf.halfEdge ⟨0, by decide⟩ false false = (⟨0, by decide⟩, 2) := by
  decide +kernel

/-- However the labels at a crossing are turned, a half-edge is on its side. -/
theorem halfEdge_spec :
    (∀ c o l, virtualTrefoilRelabelled.orientation.out
          (virtualTrefoilRelabelled.halfEdge c o l) = o ∧
        virtualTrefoilRelabelled.orientation.out (virtualTrefoilRelabelled.code.rot
          (virtualTrefoilRelabelled.halfEdge c o l)) = l) ∧
      (∀ c o l, virtualTorusReversed.orientation.out (virtualTorusReversed.halfEdge c o l) = o ∧
        virtualTorusReversed.orientation.out (virtualTorusReversed.code.rot
          (virtualTorusReversed.halfEdge c o l)) = l) ∧
      ∀ c o l, (reversed virtualTrefoil).orientation.out
          ((reversed virtualTrefoil).halfEdge c o l) = o ∧
        (reversed virtualTrefoil).orientation.out ((reversed virtualTrefoil).code.rot
          ((reversed virtualTrefoil).halfEdge c o l)) = l := by
  decide +kernel

/-- The value at a negative crossing. -/
theorem sawollekPolynomial_virtualHopf (x y : Rˣ) :
    virtualHopf.sawollekPolynomial x y =
      (1 + ((x⁻¹ : Rˣ) : R) * y) * (1 + ((y⁻¹ : Rˣ) : R)) := by
  have hb : (virtualHopf.blockMatrix x y - virtualHopf.joinMatrix).submatrix hopfIndex hopfIndex =
      !![0, -((x⁻¹ : Rˣ) : R) * y - 1; -((y⁻¹ : Rˣ) : R) - 1, 1 - ((x⁻¹ : Rˣ) : R)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp +decide [blockMatrix, joinMatrix, hopfIndex]
  have hw : virtualHopf.writhe = -1 := by decide +kernel
  rw [sawollekPolynomial, if_pos (by decide +kernel), hw,
    ← Matrix.det_submatrix_equiv_self hopfIndex, hb, Matrix.det_fin_two]
  simp
  ring

/-- Two numerical values, `x = 2` and `y = 3` in the field with seven elements. -/
theorem sawollekPolynomial_values :
    virtualHopf.sawollekPolynomial (⟨2, 4, by decide, by decide⟩ : (ZMod 7)ˣ)
        ⟨3, 5, by decide, by decide⟩ = 1 ∧
      virtualTrefoil.sawollekPolynomial (⟨2, 4, by decide, by decide⟩ : (ZMod 7)ˣ)
        ⟨3, 5, by decide, by decide⟩ = 2 ^ 2 + 2 ^ 2 * 5 + 2 * 3 - 2 * 5 - 3 - 1 := by
  decide +kernel

/-- It is zero without classical crossings and when a component meets none. -/
theorem sawollekPolynomial_zero (x y : Rˣ) :
    (circles 1).sawollekPolynomial x y = 0 ∧ kinkVirtual.sawollekPolynomial x y = 0 ∧
      bigonVirtual.sawollekPolynomial x y = 0 :=
  ⟨if_neg (by decide +kernel), if_neg (by decide +kernel), if_neg (by decide +kernel)⟩

/-- At `x = (s t)⁻¹`, `y = -t⁻¹` it is a unit times the generalised Alexander polynomial at `s⁻¹`,
`t⁻¹`: the unit is `-(s t)⁻²` for the virtual trefoil and `s t` for the virtual Hopf link. -/
theorem sawollekPolynomial_substituted (s t : Rˣ) :
    virtualTrefoil.generalizedAlexanderPolynomial s⁻¹ t⁻¹ =
        -((s ^ 2 * t ^ 2 : Rˣ) : R) * virtualTrefoil.sawollekPolynomial (s * t)⁻¹ (-t⁻¹) ∧
      virtualHopf.generalizedAlexanderPolynomial s⁻¹ t⁻¹ =
        (((s * t)⁻¹ : Rˣ) : R) * virtualHopf.sawollekPolynomial (s * t)⁻¹ (-t⁻¹) := by
  constructor
  · rw [generalizedAlexanderPolynomial_virtualTrefoil, sawollekPolynomial_virtualTrefoil]
    have hst := (s * t).mul_inv
    have ht := t.mul_inv
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, inv_neg, inv_inv] at *
    generalize ((s * t)⁻¹ : Rˣ).val = a at *
    generalize ((t⁻¹ : Rˣ) : R) = b at *
    generalize (s : R) = s at *
    generalize (t : R) = t at *
    linear_combination ((s * t * a + 1) * (1 - t) + s * t * (t - b)) * hst -
      (s - s ^ 2 * t) * ht
  · rw [generalizedAlexanderPolynomial_virtualHopf, sawollekPolynomial_virtualHopf]
    have hs := s.mul_inv
    have ht := t.mul_inv
    simp only [mul_inv, Units.val_mul, Units.val_neg, inv_neg, inv_inv] at *
    generalize ((s⁻¹ : Rˣ) : R) = a at *
    generalize ((t⁻¹ : Rˣ) : R) = b at *
    generalize (s : R) = s at *
    generalize (t : R) = t at *
    linear_combination (a + b - t * b - 1) * ht + (b * (t * b) - t * b * (t * b)) * hs

/-! ### A diagram with crossings of both signs -/

instance : Fact (Diagram.IsPlanarPairing (gluing (n := 4)
    [7, 6, 5, 13, 10, 2, 1, 0, 15, 14, 4, 12, 11, 3, 9, 8])) :=
  ⟨by decide +kernel⟩

/-- The closure of the virtual braid `σ₁ v₁ v₂ σ₂⁻¹`, a knot with crossings of both signs. -/
def mixedSigns : OrientedDiagram where
  code :=
    { numCrossings := 4
      edge := gluing [7, 6, 5, 13, 10, 2, 1, 0, 15, 14, 4, 12, 11, 3, 9, 8]
      edge_edge := by decide +kernel
      edge_ne := by decide +kernel
      isOver := Diagram.PD.overOfOdd ![false, false, false, true]
      isOver_rot := Diagram.PD.overOfOdd_rot _
      loops := 0 }
  isVirtual := ![false, true, true, false]
  orientation := ⟨upwards, by decide +kernel, by decide +kernel, fun _ => true⟩

/-- Its passages, over or left before under or right. -/
def mixedIndex : Fin 4 ≃ mixedSigns.Passage where
  toFun := ![(⟨⟨0, by decide⟩, by decide⟩, true), (⟨⟨0, by decide⟩, by decide⟩, false),
    (⟨⟨3, by decide⟩, by decide⟩, true), (⟨⟨3, by decide⟩, by decide⟩, false)]
  invFun p := ⟨2 * (p.1.1.val / 3) + (if p.2 then 0 else 1), by revert p; decide +kernel⟩
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The rows of the relations of a knot with crossings of both signs, one block of each kind. -/
theorem relationMatrix_mixedSigns (s t : Rˣ) :
    (mixedSigns.relationMatrix s t).submatrix mixedIndex (fun j => Sum.inl (mixedIndex j)) =
      !![((s⁻¹ : Rˣ) : R) - 1, 0, 0, 0; 1 - (((s * t)⁻¹ : Rˣ) : R), ((t⁻¹ : Rˣ) : R), -1, 0;
        0, -1, (s : R), 0; 0, 0, 1 - (s : R) * t, (t : R) - 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp +decide [relationMatrix, mixedIndex]

/-- Its printed `M - P`: a block `M₊` and a block `M₋` whose four short arcs are not two alike. -/
theorem squareMatrix_mixedSigns (s t : Rˣ) :
    (mixedSigns.squareMatrix s t).submatrix mixedIndex mixedIndex =
      !![((s⁻¹ : Rˣ) : R) - 1, 0, 0, 0; 1 - (((s * t)⁻¹ : Rˣ) : R), ((t⁻¹ : Rˣ) : R), -1, 0;
        0, -1, (s : R), 0; 0, 0, 1 - (s : R) * t, (t : R) - 1] :=
  relationMatrix_mixedSigns s t

/-- The polynomial is not symmetrical in the two variables. -/
theorem generalizedAlexanderPolynomial_mixedSigns (s t : Rˣ) :
    mixedSigns.generalizedAlexanderPolynomial s t =
      (((s⁻¹ : Rˣ) : R) - 1) * ((t : R) - 1) * ((s : R) * (t⁻¹ : Rˣ) - 1) := by
  rw [generalizedAlexanderPolynomial, if_pos (by decide +kernel),
    ← Matrix.det_submatrix_equiv_self mixedIndex, squareMatrix_mixedSigns]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- The block `M₋` of Sawollek between half-edges that are not two alike. -/
theorem sawollekMatrix_mixedSigns (x y : Rˣ) :
    (mixedSigns.blockMatrix x y - mixedSigns.joinMatrix).submatrix mixedIndex mixedIndex =
      !![1 - (x : R), -(y : R), 0, -1; -((x : R) * (y⁻¹ : Rˣ)) - 1, 0, 0, 0;
        0, -1, 0, -((x⁻¹ : Rˣ) : R) * y;
        0, 0, -((y⁻¹ : Rˣ) : R) - 1, 1 - ((x⁻¹ : Rˣ) : R)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp +decide [blockMatrix, joinMatrix, mixedIndex]

theorem sawollekPolynomial_mixedSigns (x y : Rˣ) :
    mixedSigns.sawollekPolynomial x y =
      -((1 + (y : R) * (x⁻¹ : Rˣ)) * (1 + y) * ((x : R) * (y⁻¹ : Rˣ) * (y⁻¹ : Rˣ) - 1)) := by
  have hw : mixedSigns.writhe = 0 := by decide +kernel
  rw [sawollekPolynomial, if_pos (by decide +kernel), hw,
    ← Matrix.det_submatrix_equiv_self mixedIndex, sawollekMatrix_mixedSigns]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  grind [Units.mul_inv]

/-- There too the two polynomials agree up to a unit. -/
theorem sawollekPolynomial_substituted_mixedSigns (s t : Rˣ) :
    mixedSigns.generalizedAlexanderPolynomial s⁻¹ t⁻¹ =
      -mixedSigns.sawollekPolynomial (s * t)⁻¹ (-t⁻¹) := by
  rw [generalizedAlexanderPolynomial_mixedSigns, sawollekPolynomial_mixedSigns]
  simp
  grind [Units.mul_inv, Units.inv_mul]

/-- Sawollek's polynomial vanishes on the classical diagrams of the Hopf link and of the curls. -/
theorem sawollekPolynomial_classical (x y : Rˣ) :
    hopf.sawollekPolynomial x y = 0 ∧ kinkPositive.sawollekPolynomial x y = 0 ∧
      kinkNegative.sawollekPolynomial x y = 0 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals rw [sawollekPolynomial, if_pos (by decide +kernel)]
  · have hm : (hopf.blockMatrix x y - hopf.joinMatrix).submatrix classicalHopfIndex
        classicalHopfIndex = !![1 - (x : R), -(y : R), -1, 0;
          -((x * y⁻¹ : Rˣ) : R), 0, 0, -1;
          -1, 0, 1 - (x : R), -(y : R); 0, -1, -((x * y⁻¹ : Rˣ) : R), 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp +decide [blockMatrix, joinMatrix, classicalHopfIndex]
    have h : (hopf.blockMatrix x y - hopf.joinMatrix).det = 0 := by
      rw [← Matrix.det_submatrix_equiv_self classicalHopfIndex, hm]
      simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
      grind [Units.mul_inv]
    simp [h]
  · have h : (kinkPositive.blockMatrix x y - kinkPositive.joinMatrix).det = 0 := by
      rw [← Matrix.det_submatrix_equiv_self positiveKinkIndex, Matrix.det_fin_two]
      simp +decide [blockMatrix, joinMatrix, positiveKinkIndex]
      linear_combination (-(x : R)) * (Units.mul_inv y)
    simp [h]
  · have h : (kinkNegative.blockMatrix x y - kinkNegative.joinMatrix).det = 0 := by
      rw [← Matrix.det_submatrix_equiv_self negativeKinkIndex, Matrix.det_fin_two]
      simp +decide [blockMatrix, joinMatrix, negativeKinkIndex]
    simp [h]

/-! ### Sawollek's theorems and the diagrams outside the formula -/

/-- At every crossing of every diagram a half-edge is on its side. -/
theorem halfEdge_out_rot (X : OrientedDiagram) (c : X.code.Crossing) (o l : Bool) :
    X.orientation.out (X.halfEdge c o l) = o ∧
      X.orientation.out (X.code.rot (X.halfEdge c o l)) = l := by
  have h := Reidemeister.out_eq_localOut X.code X.orientation c
  generalize X.orientation.out (c, 0) = a, X.orientation.out (c, 1) = b at h
  simp only [halfEdge, h]
  cases a <;> cases b <;> cases o <;> cases l <;>
    simp +decide [Diagram.PD.rot, h, Reidemeister.localOut]

open Reidemeister in
/-- At a crossing of sign `ε` the over strand leaves by the half-edge whose diagonal entry is
`1 - x ^ ε`, and the under strand by the one whose diagonal entry is `0`. -/
theorem blockMatrix_diagonal (X : OrientedDiagram) (x y : Rˣ) (c : X.ClassicalCrossing)
    (l upper : Bool)
    (h : X.halfEdge c.1 true l = pdOutDart X.code X.orientation (c.1, upper)) :
    X.blockMatrix x y (c, l) (c, l) =
      if upper then 1 - ((x ^ X.code.sign X.orientation c.1 : Rˣ) : R) else 0 := by
  have h' := congrArg (fun d => (Reidemeister.pdPassage X.code d).2) h
  simp only [(Alexander.halfEdge_eq X c.1 l).2, pdPassage_pdOutDart] at h'
  subst h'
  have hs := gaussOfPD_sgn X.code X.orientation c.1
  rw [blockMatrix, Diagram.PD.sign, ← hs]
  cases (gaussOfPD X.code X.orientation).sgn c.1 <;> cases l <;> simp

/-- Diagrams of one virtual link have polynomials that differ by a power of `x` alone, with no
sign and no power of `y`. -/
theorem sawollekPolynomial_invariant (x y : Rˣ) {X Y : OrientedDiagram} (h : X.Equivalent Y) :
    ∃ k : ℤ, Y.sawollekPolynomial x y = ((x ^ k : Rˣ) : R) * X.sawollekPolynomial x y :=
  FurtherTheory.Sawollek.exists_zpow_mul_of_equivalent x y h

/-- It vanishes on diagrams without virtual crossings, and on all diagrams of classical links. -/
theorem sawollekPolynomial_vanish (x y : Rˣ) (X : OrientedDiagram) :
    ((∀ c, X.isVirtual c = false) → X.sawollekPolynomial x y = 0) ∧
      (X.IsClassical → X.sawollekPolynomial x y = 0) :=
  ⟨fun h => FurtherTheory.Sawollek.sawollekPolynomial_eq_zero_of_isClassical X x y
      ⟨X, .refl _, h⟩,
    FurtherTheory.Sawollek.sawollekPolynomial_eq_zero_of_isClassical X x y⟩

/-- The polynomial of a disjoint sum of two diagrams, neither empty, is the product. -/
theorem sawollekPolynomial_disjointSum (x y : Rˣ) (X Y : OrientedDiagram)
    (hX : 0 < X.numCrossingFreeComponents + X.numClassical)
    (hY : 0 < Y.numCrossingFreeComponents + Y.numClassical) :
    (FurtherTheory.Sawollek.splitUnion X Y).sawollekPolynomial x y =
      X.sawollekPolynomial x y * Y.sawollekPolynomial x y :=
  FurtherTheory.Sawollek.sawollekPolynomial_splitUnion X Y x y hX hY

/-- Every virtual link has a diagram each of whose components meets a classical crossing. -/
theorem exists_diagram_every_component_crossed (X : OrientedDiagram)
    (hX : 0 < X.code.numComponentsB) :
    ∃ Y, X.Equivalent Y ∧ Y.numCrossingFreeComponents = 0 ∧ 0 < Y.numClassical :=
  FurtherTheory.Sawollek.exists_equivalent_numCrossingFreeComponents_eq_zero X hX

/-- Any function that is an invariant up to powers of `x` and is `(-1) ^ w det (M - P)` on the
diagrams each of whose components meets a classical crossing is this polynomial up to powers of
`x` on every diagram with a component. -/
theorem sawollekPolynomial_unique (x y : Rˣ) (F : OrientedDiagram → R)
    (hinv : ∀ X Y : OrientedDiagram, X.Equivalent Y → ∃ k : ℤ, F Y = ((x ^ k : Rˣ) : R) * F X)
    (hformula : ∀ X : OrientedDiagram, X.numCrossingFreeComponents = 0 → 0 < X.numClassical →
      F X = (((-1 : Rˣ) ^ X.writhe : Rˣ) : R) * (X.blockMatrix x y - X.joinMatrix).det)
    (X : OrientedDiagram) (hX : 0 < X.code.numComponentsB) :
    ∃ k : ℤ, F X = ((x ^ k : Rˣ) : R) * X.sawollekPolynomial x y :=
  FurtherTheory.Sawollek.eq_sawollekPolynomial_of_invariant x y F hinv hformula X hX

/-- The determinant does not see a split circle and is zero once that circle has a curl. -/
theorem det_beside_circle (x y : Rˣ) (X : OrientedDiagram) :
    let A := FurtherTheory.Sawollek.splitUnion X (circles 1)
    let B := FurtherTheory.Sawollek.splitUnion X kinkPositive
    A.Equivalent B ∧
      (A.blockMatrix x y - A.joinMatrix).det = (X.blockMatrix x y - X.joinMatrix).det ∧
      (B.blockMatrix x y - B.joinMatrix).det = 0 :=
  ⟨.rel _ _ (Or.inr (Or.inl (Or.inl (FurtherTheory.Sawollek.addsCurl_splitUnion X)))),
    FurtherTheory.Sawollek.det_splitUnion_of_numClassical_eq_zero x y X rfl,
    FurtherTheory.Sawollek.det_splitUnion_kinkPositive x y X⟩

/-- An invariant that is `(-1) ^ w det (M - P)` where every component meets a classical crossing
is zero on a diagram with a component that meets none. -/
theorem invariant_eq_zero_of_crossingFree (x y : Rˣ) (F : OrientedDiagram → R)
    (hinv : ∀ X Y : OrientedDiagram, X.Equivalent Y → ∃ k : ℤ, F Y = ((x ^ k : Rˣ) : R) * F X)
    (hformula : ∀ X : OrientedDiagram, X.numCrossingFreeComponents = 0 → 0 < X.numClassical →
      F X = (((-1 : Rˣ) ^ X.writhe : Rˣ) : R) * (X.blockMatrix x y - X.joinMatrix).det)
    (X : OrientedDiagram) (hm : X.numCrossingFreeComponents ≠ 0) : F X = 0 :=
  FurtherTheory.Sawollek.eq_zero_of_invariant_of_crossingFree x y X F hinv hformula hm

/-- The determinant that forgets a circle is no invariant: beside the virtual Hopf link it is not
zero, and after a curl on the circle it is zero. -/
theorem det_forgetting_circle_not_invariant :
    let X := FurtherTheory.Sawollek.splitUnion virtualHopf (circles 1)
    let Y := FurtherTheory.Sawollek.splitUnion virtualHopf kinkPositive
    X.Equivalent Y ∧ X.numCrossingFreeComponents = 1 ∧ Y.numCrossingFreeComponents = 0 ∧
      (X.blockMatrix (1 : ℤˣ) 1 - X.joinMatrix).det ≠ 0 ∧
      (Y.blockMatrix (1 : ℤˣ) 1 - Y.joinMatrix).det = 0 ∧
      X.sawollekPolynomial (1 : ℤˣ) 1 = 0 := by
  intro X Y
  have hE : X.Equivalent Y :=
    .rel _ _ (Or.inr (Or.inl (Or.inl (FurtherTheory.Sawollek.addsCurl_splitUnion virtualHopf))))
  have hX : X.numCrossingFreeComponents = 1 := by
    rw [FurtherTheory.Sawollek.numCrossingFreeComponents_splitUnion]
    decide +kernel
  have hY : Y.numCrossingFreeComponents = 0 := by
    rw [FurtherTheory.Sawollek.numCrossingFreeComponents_splitUnion]
    decide +kernel
  have hn : 0 < Y.numClassical := by
    rw [FurtherTheory.Sawollek.numClassical_splitUnion]
    decide +kernel
  refine ⟨hE, hX, hY, ?_,
    FurtherTheory.Sawollek.det_eq_zero_of_equivalent_of_crossingFree 1 1 hE (by omega) hY hn,
    if_neg fun h => by omega⟩
  rw [FurtherTheory.Sawollek.det_splitUnion]
  decide +kernel

/-- Ring maps carry the polynomial at `x`, `y` to the polynomial at their images, so that over
`ℤ[x, x⁻¹, y, y⁻¹]` it gives all the others. -/
theorem map_sawollekPolynomial {S : Type} [CommRing S] (f : R →+* S) (X : OrientedDiagram)
    (x y : Rˣ) :
    f (X.sawollekPolynomial x y) =
      X.sawollekPolynomial (Units.map (f : R →* S) x) (Units.map (f : R →* S) y) := by
  unfold sawollekPolynomial
  split_ifs
  · rw [map_mul, RingHom.map_det]
    refine congrArg₂ (· * ·) ?_ (congrArg Matrix.det ?_)
    · exact (congrArg Units.val (map_zpow (Units.map (f : R →* S)) (-1) X.writhe)).trans
        (by rw [show Units.map (f : R →* S) (-1) = -1 from Units.ext (by simp)])
    · ext p q
      rcases p with ⟨c, _ | _⟩ <;> rcases q with ⟨d, _ | _⟩ <;>
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, blockMatrix,
          joinMatrix] <;>
        split_ifs <;> simp
  · exact map_zero f

/-! ### The Alexander module -/

/-- At a positive crossing of the virtual trefoil the semi-arc that goes out over is `s` times the
one coming in over. -/
theorem alexanderModule_over :
    Pi.single (Sum.inl (trefoilIndex 3) : virtualTrefoil.SemiArc) (1 : AlexanderRing) -
        (sUnit : AlexanderRing) • Pi.single (Sum.inl (trefoilIndex 0)) 1 ∈
      LinearMap.ker (show (virtualTrefoil.SemiArc → AlexanderRing) →ₗ[AlexanderRing]
          (virtualTrefoil.alexanderModule sUnit⁻¹ tUnit⁻¹) from Submodule.mkQ _) := by
  refine (Submodule.Quotient.mk_eq_zero _).2 ?_
  show _ ∈ Submodule.span AlexanderRing
    (Set.range (virtualTrefoil.relationMatrix sUnit⁻¹ tUnit⁻¹))
  convert Submodule.neg_mem _ (Submodule.subset_span (R := AlexanderRing)
    (Set.mem_range_self (f := virtualTrefoil.relationMatrix sUnit⁻¹ tUnit⁻¹)
      (trefoilIndex 0))) using 1
  funext e
  rcases e with q | i
  · obtain ⟨j, rfl⟩ := trefoilIndex.surjective q
    fin_cases j <;> simp +decide [relationMatrix, trefoilIndex]
  · exact Fin.elim0 (Fin.cast numCrossingFreeComponents_examples.2.2.2.2.2.1 i)

/-- The semi-arc that goes out under is `t` times the one coming in under plus `1 - s t` times the
one coming in over. -/
theorem alexanderModule_under :
    Pi.single (Sum.inl (trefoilIndex 2) : virtualTrefoil.SemiArc) (1 : AlexanderRing) -
        (tUnit : AlexanderRing) • Pi.single (Sum.inl (trefoilIndex 1)) 1 -
        (1 - (sUnit : AlexanderRing) * tUnit) • Pi.single (Sum.inl (trefoilIndex 0)) 1 ∈
      LinearMap.ker (show (virtualTrefoil.SemiArc → AlexanderRing) →ₗ[AlexanderRing]
          (virtualTrefoil.alexanderModule sUnit⁻¹ tUnit⁻¹) from Submodule.mkQ _) := by
  refine (Submodule.Quotient.mk_eq_zero _).2 ?_
  show _ ∈ Submodule.span AlexanderRing
    (Set.range (virtualTrefoil.relationMatrix sUnit⁻¹ tUnit⁻¹))
  convert Submodule.neg_mem _ (Submodule.subset_span (R := AlexanderRing)
    (Set.mem_range_self (f := virtualTrefoil.relationMatrix sUnit⁻¹ tUnit⁻¹)
      (trefoilIndex 1))) using 1
  funext e
  rcases e with q | i
  · obtain ⟨j, rfl⟩ := trefoilIndex.surjective q
    fin_cases j <;> simp +decide [relationMatrix, trefoilIndex, mul_comm]
  · exact Fin.elim0 (Fin.cast numCrossingFreeComponents_examples.2.2.2.2.2.1 i)

/-- The determinant kills the quotient by the rows of the relations. -/
theorem det_smul_single_mem (X : OrientedDiagram) (hX : X.numCrossingFreeComponents = 0)
    (q : X.Passage) (a : AlexanderRing) :
    Pi.single (Sum.inl q : X.SemiArc) ((X.squareMatrix sUnit⁻¹ tUnit⁻¹).det * a) ∈
      Submodule.span AlexanderRing (Set.range (X.relationMatrix sUnit⁻¹ tUnit⁻¹)) := by
  have h : Pi.single (Sum.inl q : X.SemiArc) ((X.squareMatrix sUnit⁻¹ tUnit⁻¹).det * a) =
      ∑ p, (a * (X.squareMatrix sUnit⁻¹ tUnit⁻¹).adjugate q p) •
        X.relationMatrix sUnit⁻¹ tUnit⁻¹ p := by
    funext e
    rcases e with r | i
    · have h' := congrFun (congrFun (Matrix.adjugate_mul (X.squareMatrix sUnit⁻¹ tUnit⁻¹)) q) r
      rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at h'
      rw [Finset.sum_apply, Pi.single_apply]
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
      rw [show (∑ p, (X.squareMatrix sUnit⁻¹ tUnit⁻¹).adjugate q p *
          X.relationMatrix sUnit⁻¹ tUnit⁻¹ p (Sum.inl r)) = _ from h']
      by_cases hqr : q = r
      · subst hqr; simp [mul_comm]
      · simp [hqr, Ne.symm hqr]
    · exact Fin.elim0 (Fin.cast hX i)
  rw [h]
  exact Submodule.sum_mem _ fun p _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)

/-- The polynomial kills the module. -/
theorem generalizedAlexanderPolynomial_smul (X : OrientedDiagram)
    (hX : X.numCrossingFreeComponents = 0) (m : X.alexanderModule sUnit⁻¹ tUnit⁻¹) :
    X.generalizedAlexanderPolynomial sUnit⁻¹ tUnit⁻¹ • m = 0 := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  rw [generalizedAlexanderPolynomial, if_pos hX]
  refine (Submodule.Quotient.mk_eq_zero _).2 ?_
  have hv : (X.squareMatrix sUnit⁻¹ tUnit⁻¹).det • v =
      ∑ e, Pi.single e ((X.squareMatrix sUnit⁻¹ tUnit⁻¹).det * v e) :=
    funext fun e => by simp [Finset.sum_apply, Pi.single_apply]
  show (X.squareMatrix sUnit⁻¹ tUnit⁻¹).det • v ∈ _
  refine (congrArg (· ∈ _) hv).mpr (Submodule.sum_mem _ fun e _ => ?_)
  rcases e with q | i
  · exact det_smul_single_mem X hX q _
  · exact Fin.elim0 (Fin.cast hX i)

/-- The module of a circle without crossings is not zero: the circle is a generator of its own. -/
theorem alexanderModule_circle : ¬ Subsingleton ((circles 1).alexanderModule sUnit⁻¹ tUnit⁻¹) := by
  intro h
  have h' := (Submodule.Quotient.mk_eq_zero
    (Submodule.span AlexanderRing (Set.range ((circles 1).relationMatrix sUnit⁻¹ tUnit⁻¹)))).1
    (h.elim (Submodule.Quotient.mk (Pi.single (Sum.inr ⟨0, Nat.one_pos⟩) 1)) 0)
  rw [show Set.range ((circles 1).relationMatrix sUnit⁻¹ tUnit⁻¹) = ∅ from
    Set.range_eq_empty_iff.2 ⟨fun p => p.1.1.elim0⟩, Submodule.span_empty, Submodule.mem_bot,
    Pi.single_eq_zero_iff] at h'
  exact one_ne_zero h'

/-- A circle next to the virtual Hopf link is in none of its relations. -/
theorem relationMatrix_withCircle (s t : Rˣ) (u : virtualHopfWithCircle.Passage)
    (i : Fin virtualHopfWithCircle.numCrossingFreeComponents) :
    virtualHopfWithCircle.relationMatrix s t u (Sum.inr i) = 0 := rfl

/-- At `s = t = 1` the relations of the virtual Hopf link are empty: its module is free on the two
short arcs. -/
theorem alexanderModule_virtualHopf (v : virtualHopf.SemiArc → ℤ)
    (h : v ∈ virtualHopf.relationSubmodule (1 : ℤˣ) 1) : v = 0 := by
  have h0 : ∀ p e, virtualHopf.relationMatrix (1 : ℤˣ) 1 p e = 0 := by
    intro p e
    rcases e with q | i
    · obtain ⟨j, rfl⟩ := hopfIndex.surjective q
      obtain ⟨k, rfl⟩ := hopfIndex.surjective p
      fin_cases j <;> fin_cases k <;> decide +kernel
    · rfl
  have hr : Set.range (virtualHopf.relationMatrix (1 : ℤˣ) 1) ⊆ {0} := by
    rintro _ ⟨p, rfl⟩
    exact funext (h0 p)
  have h' := Submodule.span_mono hr (R := ℤ) h
  simpa using h'

/-- So it is not zero. -/
theorem alexanderModule_virtualHopf_nontrivial :
    ¬ Subsingleton (virtualHopf.alexanderModule (1 : ℤˣ) 1) := fun h =>
  one_ne_zero (congrFun (alexanderModule_virtualHopf
    (fun _ => 1) ((Submodule.Quotient.mk_eq_zero _).1 (h.elim _ 0)))
      (Sum.inl (hopfIndex 0)))

/-! ### Classical links -/

/-- The trefoil is classical, and so is a circle with a virtual curl. -/
theorem isClassical_examples : trefoil.IsClassical ∧ kinkVirtual.IsClassical := by
  refine ⟨⟨trefoil, .refl _, by decide +kernel⟩, ⟨circles 1, ?_, fun c => c.elim0⟩⟩
  exact .rel _ _ (Or.inr (Or.inr (Or.inr (Or.inr DiagramMovesSanity.curl_virtual.2.2.1))))

/-- The virtual Hopf link is not classical: it needs a torus. -/
theorem not_isClassical_virtualHopf : ¬ virtualHopf.IsClassical := by
  rintro ⟨Y, hY, hc⟩
  have h : virtualHopf.arrowPolynomial = Y.arrowPolynomial :=
    (Arrow.invariant_of_equivalent hY).2 (by decide +kernel)
  have h1 := ArrowPolynomialSanity.kDegree_virtualHopf
  rw [h, ArrowPolynomialSanity.kDegree_of_classical Y hc] at h1
  omega

end Virtual.GeneralizedAlexanderSanity
