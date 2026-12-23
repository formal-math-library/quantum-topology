import Canon.Soergel.ReducedHomology
import Canon.Lemmas.Soergel.Basic
import Canon.Lemmas.Braid.ClosedBraid.FigureEight
import Canon.Lemmas.Braid.ClosedBraid.SigmaUnknot
import Canon.Lemmas.Braid.ClosedBraid.SumKnot
import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.FurtherTheory.Soergel.CrossingClass
import Canon.Lemmas.FurtherTheory.Soergel.SymmetricPiece
import Canon.Lemmas.FurtherTheory.Soergel.UnreducedHomology
import Canon.Lemmas.Homfly.Examples
import Canon.Lemmas.Homfly.LaurentList
import Canon.Lemmas.Perm.CycleCount
import Canon.Lemmas.FurtherNotions.Soergel.TwoStrandKnots
import Canon.Lemmas.Soergel.Monoidal
import Canon.Lemmas.Soergel.Yified.ElementaryTensor
import Canon.Lemmas.Soergel.Yified.FullTwistHomotopy
import Canon.Lemmas.Soergel.Yified.ReducedEuler
import Canon.Lemmas.Soergel.Yified.ThreeCycle
import Canon.Lemmas.Soergel.Yified.Lefschetz.Assembly
import Canon.Lemmas.Soergel.Yified.Lefschetz.Descent
import Canon.Lemmas.Soergel.Yified.Lefschetz.Parity
import Canon.Lemmas.Soergel.Yified.Lefschetz.Symmetry
import Canon.Lemmas.Soergel.Yified.Lefschetz.TrefoilClass
import Canon.Lemmas.Soergel.Yified.Lefschetz.Values
import Canon.Lemmas.Soergel.Yified.TautologicalBasepoint
import Canon.Lemmas.Soergel.Yified.TautologicalInvariance
import Canon.Lemmas.Soergel.Yified.TautologicalQuotient

/-!
# Tests for homology at a base point and reduced homology

For the unknot as the closure of the empty word on one strand the reduced homology is spanned by
the unit, which is not zero, has degree `(0, 0, 0)` and is killed by the tautological operators,
while the homology at the base point also keeps the exterior generator. The normalisation is
computed for one crossing and for the trefoil word, `a` has the parity of `n - e - 1`, and one
positive crossing, whose closure is the unknot, again has a non-zero class of degree `(0, 0, 0)`.
The parts are independent and span, the right-handed trefoil has its three classes, and the
variable of the base point is divided out before the homology is taken. `F l` is induced by `u l`
when only the base point has a dot-sliding homotopy, `F 2` in general by `u 2` and the sum of the
products of two homotopies along the cycle, and the operators do not depend on the base point.
On a cycle of three strands the correction contributes as much as `u 2`; `u 2` of the full twist
and of words of crossings has the values of the source. Dividing by another combination of the
variables, or adding the two actions, would lose classes computed here. The figure-eight knot has
classes of both parities of the homological degree in `a`-degree `0`, and the unlink of two components
is `a⁻¹ q (1 + a² t) / (1 - q²)`. The triply graded homology is reduced homology times the polynomials
in the variable and the exterior generator of the base point.
-/

namespace Soergel.ReducedHomologySanity

noncomputable section

open Soergel BimoduleComplex
open scoped Manifold TensorProduct

variable {k : Type} [CommRing k] {n : ℕ}

theorem koszulOn_regular (S : Finset (Fin n)) : (Soergel.regular k n).koszulOn S = 0 := by
  rw [koszulOn]
  exact Finset.sum_eq_zero fun i _ => by
    rw [show (Soergel.regular k n).theta i = 0 from sub_self _, map_zero, zero_mul]

/-- The class of a cochain on the polynomial ring. -/
def hcls (S : Finset (Fin n)) :
    (Soergel.regular k n).KoszulCochains S →ₗ[k] (Soergel.regular k n).HochschildTotal S :=
  ((LinearMap.range ((Soergel.regular k n).koszulOn S)).submoduleOf
    (LinearMap.ker ((Soergel.regular k n).koszulOn S))).mkQ ∘ₗ
    LinearMap.codRestrict _ LinearMap.id fun v =>
      LinearMap.mem_ker.mpr (LinearMap.congr_fun (koszulOn_regular S) v)

theorem hcls_surjective (S : Finset (Fin n)) :
    Function.Surjective (hcls (k := k) S) := fun z => by
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ z
  exact ⟨v.1, rfl⟩

theorem basepointD_regular (S : Finset (Fin n)) (r : Fin n) :
    TwistedAction.basepointD (Soergel.regular k n) S r = 0 := by
  have hd : (Soergel.regular k n).hochschildDifferential S = 0 := by
    rw [hochschildDifferential]
    convert map_zero ((Soergel.regular k n).hochschildEnd S)
    exact Subtype.ext rfl
  refine Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)
  change Submodule.Quotient.mk ((Soergel.regular k n).hochschildDifferential S v) = _
  rw [hd]
  rfl

/-- A boundary gives the zero class at the base point. -/
theorem boundary_class_eq_zero (M : BimoduleComplex k n) (S : Finset (Fin n)) (r : Fin n)
    (z : M.HochschildTotal S ⧸ LinearMap.range (TwistedAction.hochschildX M S r))
    (h : TwistedAction.basepointD M S r z ∈ LinearMap.ker (TwistedAction.basepointD M S r)) :
    (Submodule.Quotient.mk ⟨TwistedAction.basepointD M S r z, h⟩ : M.BasepointHomology S r) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr ⟨z, rfl⟩

/-- The class at the base point of a cochain on the polynomial ring. -/
def bcls (S : Finset (Fin n)) (r : Fin n) :
    (Soergel.regular k n).KoszulCochains S →ₗ[k]
      (Soergel.regular k n).BasepointHomology S r :=
  ((LinearMap.range (TwistedAction.basepointD (Soergel.regular k n) S r)).submoduleOf
    (LinearMap.ker (TwistedAction.basepointD (Soergel.regular k n) S r))).mkQ ∘ₗ
    LinearMap.codRestrict _
      ((LinearMap.range (TwistedAction.hochschildX (Soergel.regular k n) S r)).mkQ ∘ₗ hcls S)
      fun _ => LinearMap.mem_ker.mpr (LinearMap.congr_fun (basepointD_regular S r) _)

theorem bcls_surjective (S : Finset (Fin n)) (r : Fin n) :
    Function.Surjective (bcls (k := k) S r) := fun z => by
  obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ z
  obtain ⟨v, hv⟩ := Submodule.mkQ_surjective _ w.1
  obtain ⟨φ, rfl⟩ := hcls_surjective S v
  refine ⟨φ, congrArg (Submodule.mkQ _) (Subtype.ext ?_)⟩
  exact hv

/-- A cochain whose class at the base point vanishes is a multiple of the variable of the base
point. -/
theorem eq_X_mul_of_bcls_eq_zero (S : Finset (Fin n)) (r : Fin n)
    (φ : (Soergel.regular k n).KoszulCochains S) (h : bcls S r φ = 0) :
    ∃ ψ : (Soergel.regular k n).KoszulCochains S,
      ∀ I, φ I = (Soergel.regular k n).xl r (ψ I) := by
  obtain ⟨t, ht⟩ := (Submodule.Quotient.mk_eq_zero _).mp h
  have h1 := ht.symm.trans (LinearMap.congr_fun (basepointD_regular S r) t)
  obtain ⟨s, hs⟩ := (Submodule.Quotient.mk_eq_zero _).mp h1
  obtain ⟨ψ, rfl⟩ := hcls_surjective S s
  obtain ⟨u, hu⟩ := (Submodule.Quotient.eq _).mp hs
  refine ⟨ψ, fun I => ?_⟩
  have h2 := congrFun (hu.symm.trans (LinearMap.congr_fun (koszulOn_regular S) u)) I
  exact (sub_eq_zero.mp h2).symm

/-- The unit cochain. -/
def unit (S : Finset (Fin n)) : (Soergel.regular k n).KoszulCochains S :=
  fun I => if I.1 = ∅ then (1 : MvPolynomial (Fin n) k) else (0 : MvPolynomial (Fin n) k)

theorem one_ne_X_mul [Nontrivial k] (r : Fin n) (p : MvPolynomial (Fin n) k) :
    (1 : MvPolynomial (Fin n) k) ≠ MvPolynomial.X r * p := fun h => by
  simpa using congrArg MvPolynomial.constantCoeff h

/-- The unit is not zero at the base point. -/
theorem bcls_unit_ne_zero [Nontrivial k] (S : Finset (Fin n)) (r : Fin n) :
    bcls (k := k) S r (unit S) ≠ 0 := fun h => by
  obtain ⟨ψ, hψ⟩ := eq_X_mul_of_bcls_eq_zero S r _ h
  exact one_ne_X_mul r (ψ ⟨∅, Finset.empty_subset _⟩)
    ((if_pos rfl).symm.trans (hψ ⟨∅, Finset.empty_subset _⟩))

/-- The exterior generator of the base point is kept when `S` has all the variables. -/
theorem bcls_wedge_ne_zero [Nontrivial k] (r : Fin n) :
    bcls (k := k) Finset.univ r
      ((Soergel.regular k n).exteriorMul Finset.univ r (unit Finset.univ)) ≠ 0 := fun h => by
  obtain ⟨ψ, hψ⟩ := eq_X_mul_of_bcls_eq_zero _ r _ h
  have h1 := hψ ⟨{r}, Finset.subset_univ _⟩
  rw [exteriorMul_apply, if_pos (Finset.mem_singleton_self r)] at h1
  have hs : koszulSign ({r} : Finset (Fin n)) r = 1 := by simp [koszulSign, Finset.filter_singleton]
  rw [hs, one_smul] at h1
  exact one_ne_X_mul r (ψ ⟨{r}, Finset.subset_univ _⟩) (Eq.trans (by simp [unit]) h1)

theorem exists_eq_C_add (p : MvPolynomial (Fin 1) k) :
    ∃ (c : k) (q : MvPolynomial (Fin 1) k), p = MvPolynomial.C c + MvPolynomial.X 0 * q := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨a, 0, by simp⟩
  | add p q hp hq =>
    obtain ⟨c, p', rfl⟩ := hp
    obtain ⟨c', q', rfl⟩ := hq
    exact ⟨c + c', p' + q', by rw [map_add]; ring⟩
  | mul_X p j hp =>
    exact ⟨0, p, by rw [Subsingleton.elim j 0, map_zero]; ring⟩

/-- The reduced homology of the empty word on one strand, the unknot, is spanned by the unit. -/
theorem unknot_span (z : ReducedHomology k 1 [] 0) :
    ∃ c : k, z = c • bcls (k := k) (Finset.univ.erase 0) (0 : Fin 1) (unit _) := by
  obtain ⟨φ, rfl⟩ := bcls_surjective (k := k) (Finset.univ.erase 0) (0 : Fin 1) z
  have hI : ∀ I : {I : Finset (Fin 1) // I ⊆ Finset.univ.erase 0}, I.1 = ∅ := fun I =>
    Finset.subset_empty.mp (fun i hi =>
      absurd (Subsingleton.elim i 0) (Finset.ne_of_mem_erase (I.2 hi)))
  obtain ⟨c, q, hq⟩ := exists_eq_C_add (k := k) (φ ⟨∅, Finset.empty_subset _⟩)
  refine ⟨c, ?_⟩
  have hφ : φ = c • unit (k := k) _ +
      (Soergel.regular k 1).componentwise (Finset.univ.erase 0) ((Soergel.regular k 1).xl 0)
        (fun _ => q) := by
    funext I
    have he : I = ⟨∅, Finset.empty_subset _⟩ := Subtype.ext (hI I)
    subst he
    refine hq.trans ?_
    change _ = c • (1 : MvPolynomial (Fin 1) k) + MvPolynomial.X 0 * q
    rw [MvPolynomial.smul_eq_C_mul, mul_one]
  have h0 : bcls (k := k) (Finset.univ.erase 0) (0 : Fin 1)
      ((Soergel.regular k 1).componentwise (Finset.univ.erase 0) ((Soergel.regular k 1).xl 0)
        (fun _ => q)) = 0 := by
    refine (congrArg (Submodule.mkQ _) (Subtype.ext ?_)).trans (map_zero _)
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨hcls _ fun _ => q, rfl⟩
  rw [hφ, map_add, map_smul]
  exact (congrArg (_ + ·) h0).trans (add_zero _)

/-- The degrees of the parts of the homology at the base point in the normalised grading. -/
theorem le_reducedPiece (w : List (Fin (n - 1) × Bool)) (r : Fin n) (a' j b a q t : ℤ)
    (h1 : 2 * j - n + Multiplicative.toAdd
      (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w))) + 1 = a)
    (h2 : a' + 2 * j + n - 1 = q)
    (h3 : j - b + Multiplicative.toAdd
      (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w))) = t) :
    (rouquierEH k n w).basepointPiece (Finset.univ.erase r) r a' j b ≤
      reducedPiece k n w r a q t :=
  le_iSup_of_le a' (le_iSup_of_le j (le_iSup_of_le b (le_iSup_of_le h1 (le_iSup_of_le h2
    (le_iSup_of_le h3 le_rfl)))))

/-- The unit of the unknot has degree `(0, 0, 0)`. -/
theorem unknot_degree :
    (bcls (k := k) (Finset.univ.erase 0) (0 : Fin 1) (unit _) : ReducedHomology k 1 [] 0) ∈
      reducedPiece k 1 [] 0 0 0 0 := by
  have he : Multiplicative.toAdd (Braid.BraidGroup.exponentSum 1
      (Braid.BraidGroup.mk 1 (FreeGroup.mk ([] : List (Fin (1 - 1) × Bool))))) = 0 := by
    rw [Braid.BraidGroup.toAdd_exponentSum_mk]
    simp
  suffices hmem : (bcls (k := k) (Finset.univ.erase 0) (0 : Fin 1) (unit _) :
      ReducedHomology k 1 [] 0) ∈
        (rouquierEH k 1 []).basepointPiece (Finset.univ.erase 0) 0 0 0 0 from
    le_reducedPiece [] 0 0 0 0 0 0 0 (by rw [he]; norm_num) (by norm_num) (by rw [he]; norm_num)
      hmem
  refine ⟨⟨_, LinearMap.mem_ker.mpr (LinearMap.congr_fun (basepointD_regular _ _) _)⟩,
    ⟨hcls _ (unit _), ⟨⟨_, LinearMap.mem_ker.mpr (LinearMap.congr_fun (koszulOn_regular _) _)⟩,
      (mem_koszulPiece _ _).mpr fun I => ?_, rfl⟩, rfl⟩, rfl⟩
  change (if I.1 = ∅ then (1 : MvPolynomial (Fin 1) k) else 0) ∈ polyPiece k 1 (0 + 2 * 0) ∧ _
  split
  · refine ⟨by simpa using one_mem_polyPiece k 1, fun h => absurd ?_ h⟩
    simp [*]
  · exact ⟨zero_mem _, fun _ => if_neg ‹_›⟩

/-- The unit of the unknot is a class of degree `(0, 0, 0)` that is not zero. -/
theorem unknot_nonzero :
    ∃ z ∈ reducedPiece ℚ 1 [] 0 0 0 0, z ≠ 0 :=
  ⟨_, unknot_degree, bcls_unit_ne_zero _ _⟩

/-- For the empty word on two strands, the unlink, the exterior generator of the other strand
gives a class of degree `(1, 1, 1)`. -/
theorem unlink_nonzero :
    ∃ z ∈ reducedPiece ℚ 2 [] 0 1 1 1, z ≠ 0 := by
  let S : Finset (Fin 2) := Finset.univ.erase 0
  let φ : (Soergel.regular ℚ 2).KoszulCochains S := fun I =>
    if I.1 = {1} then (1 : MvPolynomial (Fin 2) ℚ) else (0 : MvPolynomial (Fin 2) ℚ)
  refine ⟨(bcls S (0 : Fin 2) φ : (Soergel.regular ℚ 2).BasepointHomology S 0), ?_, ?_⟩
  · have he : Multiplicative.toAdd (Braid.BraidGroup.exponentSum 2
        (Braid.BraidGroup.mk 2 (FreeGroup.mk ([] : List (Fin (2 - 1) × Bool))))) = 0 := by
      rw [Braid.BraidGroup.toAdd_exponentSum_mk]
      simp
    refine le_reducedPiece [] 0 (-2) 1 0 1 1 1 (by rw [he]; norm_num) (by norm_num)
      (by rw [he]; norm_num) ?_
    refine ⟨⟨_, LinearMap.mem_ker.mpr (LinearMap.congr_fun (basepointD_regular _ _) _)⟩,
      ⟨hcls S φ, ⟨⟨_, LinearMap.mem_ker.mpr (LinearMap.congr_fun (koszulOn_regular _) _)⟩,
        (mem_koszulPiece _ _).mpr fun I => ?_, rfl⟩, rfl⟩, rfl⟩
    change (if I.1 = {1} then (1 : MvPolynomial (Fin 2) ℚ) else 0) ∈
      polyPiece ℚ 2 (-2 + 2 * 1) ∧ _
    split
    · refine ⟨by simpa using one_mem_polyPiece ℚ 2, fun h => absurd ?_ h⟩
      simp [*]
    · exact ⟨zero_mem _, fun _ => if_neg ‹_›⟩
  · intro h
    obtain ⟨ψ, hψ⟩ := eq_X_mul_of_bcls_eq_zero S 0 φ h
    exact one_ne_X_mul (0 : Fin 2) (ψ ⟨{1}, by decide⟩)
      ((if_pos rfl).symm.trans (hψ ⟨{1}, by decide⟩))

/-- Over the field with two elements the reduced homology of the unknot has just two elements:
the exterior generator of the base point is left out. -/
theorem unknot_zmod_two_pigeonhole :
    ∀ x y z : ReducedHomology (ZMod 2) 1 [] 0, x = y ∨ x = z ∨ y = z := by
  intro x y z
  obtain ⟨a, rfl⟩ := unknot_span x
  obtain ⟨b, rfl⟩ := unknot_span y
  obtain ⟨c, rfl⟩ := unknot_span z
  have h : ∀ a b c : ZMod 2, a = b ∨ a = c ∨ b = c := by decide
  rcases h a b c with h | h | h
  · exact Or.inl (by rw [h])
  · exact Or.inr (Or.inl (by rw [h]))
  · exact Or.inr (Or.inr (by rw [h]))

/-- The tautological operators vanish on the reduced homology of the unknot. -/
theorem unknot_basepointClass (l : ℕ) (hl : 2 ≤ l)
    (hσ : ∀ i, (1 : Equiv.Perm (Fin 1)).SameCycle 0 i) :
    (TwistedAction.regular k 1).basepointClass 0
      (Finset.Subset.refl (Finset.univ.erase 0)) hσ l hl = 0 := by
  have hU : (TwistedAction.regular k 1).hochschildClass (Finset.univ.erase 0) 0 l = 0 := by
    rw [TwistedAction.hochschildClass, cycleCorrection, Fintype.card_fin, Nat.sub_self,
      Finset.range_zero, Finset.sum_empty, add_zero, TwistedAction.hochschildU]
    convert map_zero ((Soergel.regular k 1).hochschildEnd (Finset.univ.erase 0))
    rfl
  have hB : (TwistedAction.regular k 1).basepointU
      (Finset.Subset.refl (Finset.univ.erase 0)) l = 0 := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)
    change Submodule.Quotient.mk
      ((TwistedAction.regular k 1).hochschildClass (Finset.univ.erase 0) 0 l v) = _
    rw [hU]
    rfl
  refine Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)
  refine (congrArg Submodule.Quotient.mk (Subtype.ext ?_)).trans (Submodule.Quotient.mk_zero _)
  exact LinearMap.congr_fun hB v.1

/-- For one positive crossing, internal degree `a'`, Hochschild degree `j` and homological degree
`b` give `a = 2 j`, `q = a' + 2 j + 1` and `t = j - b + 1`. -/
theorem reducedPiece_crossing (r : Fin 2) (a' j b : ℤ) :
    reducedPiece k 2 [(0, true)] r (2 * j) (a' + 2 * j + 1) (j - b + 1) =
      (rouquierEH k 2 [(0, true)]).basepointPiece (Finset.univ.erase r) r a' j b := by
  have he : Multiplicative.toAdd (Braid.BraidGroup.exponentSum 2
      (Braid.BraidGroup.mk 2 (FreeGroup.mk ([(0, true)] : List (Fin (2 - 1) × Bool))))) = 1 := by
    rw [Braid.BraidGroup.toAdd_exponentSum_mk]
    simp
  refine le_antisymm ?_ ?_
  · refine iSup_le fun x => iSup_le fun y => iSup_le fun z => iSup_le fun h1 => iSup_le fun h2 =>
      iSup_le fun h3 => ?_
    rw [he] at h1 h3
    rw [show x = a' by omega, show y = j by omega, show z = b by omega]
  · exact le_iSup_of_le a' (le_iSup_of_le j (le_iSup_of_le b (le_iSup_of_le (by rw [he]; ring)
      (le_iSup_of_le (by ring) (le_iSup_of_le (by rw [he]) le_rfl)))))

/-- For the trefoil word, internal degree `a'`, Hochschild degree `j` and homological degree `b`
give `a = 2 j + 2`, `q = a' + 2 j + 1` and `t = j - b + 3`. -/
theorem reducedPiece_trefoil (r : Fin 2) (a' j b : ℤ) :
    reducedPiece k 2 (List.replicate 3 (0, true)) r (2 * j + 2) (a' + 2 * j + 1) (j - b + 3) =
      (rouquierEH k 2 (List.replicate 3 (0, true))).basepointPiece (Finset.univ.erase r) r
        a' j b := by
  have he : Multiplicative.toAdd (Braid.BraidGroup.exponentSum 2 (Braid.BraidGroup.mk 2
      (FreeGroup.mk (List.replicate 3 (0, true) : List (Fin (2 - 1) × Bool))))) = 3 := by
    rw [Braid.BraidGroup.toAdd_exponentSum_mk]
    simp [List.replicate_succ]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun x => iSup_le fun y => iSup_le fun z => iSup_le fun h1 => iSup_le fun h2 =>
      iSup_le fun h3 => ?_
    rw [he] at h1 h3
    rw [show x = a' by omega, show y = j by omega, show z = b by omega]
  · exact le_iSup_of_le a' (le_iSup_of_le j (le_iSup_of_le b (le_iSup_of_le (by rw [he]; ring)
      (le_iSup_of_le (by ring) (le_iSup_of_le (by rw [he]) le_rfl)))))

/-- One positive crossing. -/
abbrev crossing : BimoduleComplex ℚ 2 :=
  (positiveEH ℚ 2 (0 : Fin (2 - 1))).tensor (Soergel.regular ℚ 2)

/-- The simple transposition as a map linear over its invariants. -/
def swapOver :
    MvPolynomial (Fin 2) ℚ →ₐ[invariants ℚ 2 (0 : Fin (2 - 1))] MvPolynomial (Fin 2) ℚ :=
  { (swapVar ℚ 2 (0 : Fin (2 - 1))).toRingHom with
    commutes' := fun s => (mem_invariants ℚ 2 _ _).mp s.2 }

/-- The map `f ⊗ g ↦ f s(g)`, for which the two actions of a variable differ by `s`. -/
def twistedMul :
    MvPolynomial (Fin 2) ℚ ⊗[invariants ℚ 2 (0 : Fin (2 - 1))] MvPolynomial (Fin 2) ℚ
      →ₐ[invariants ℚ 2 (0 : Fin (2 - 1))] MvPolynomial (Fin 2) ℚ :=
  Algebra.TensorProduct.productMap (AlgHom.id _ _) swapOver

theorem twistedMul_tmul (f g : MvPolynomial (Fin 2) ℚ) :
    twistedMul (f ⊗ₜ g) = f * swapVar ℚ 2 (0 : Fin (2 - 1)) g :=
  Algebra.TensorProduct.productMap_apply_tmul _ _ _ _

/-- The constant term. -/
def cterm : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ℚ :=
  MvPolynomial.aeval fun _ => 0

theorem cterm_swap (f : MvPolynomial (Fin 2) ℚ) :
    cterm (swapVar ℚ 2 (0 : Fin (2 - 1)) f) = cterm f :=
  DFunLike.congr_fun
    (MvPolynomial.algHom_ext fun j => by simp [cterm, swapVar] :
      cterm.comp (swapVar ℚ 2 (0 : Fin (2 - 1))) = cterm) f

/-- The factor of one positive crossing. -/
abbrev letterCrossing : BimoduleComplex ℚ 2 :=
  positiveEH ℚ 2 (0 : Fin (2 - 1))

/-- The component in `B`. -/
def inB : letterCrossing.carrier →ₗ[ℚ]
    MvPolynomial (Fin 2) ℚ ⊗[invariants ℚ 2 (0 : Fin (2 - 1))] MvPolynomial (Fin 2) ℚ :=
  LinearMap.fst ℚ (MvPolynomial (Fin 2) ℚ ⊗[invariants ℚ 2 (0 : Fin (2 - 1))]
    MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ)

/-- The component in `R`. -/
def inR : letterCrossing.carrier →ₗ[ℚ] MvPolynomial (Fin 2) ℚ :=
  LinearMap.snd ℚ (MvPolynomial (Fin 2) ℚ ⊗[invariants ℚ 2 (0 : Fin (2 - 1))]
    MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ)

theorem inB_xl (j : Fin 2) (m : letterCrossing.carrier) :
    inB (letterCrossing.xl j m) = (MvPolynomial.X j ⊗ₜ 1) * inB m :=
  rfl

theorem inB_xr (j : Fin 2) (m : letterCrossing.carrier) :
    inB (letterCrossing.xr j m) = (1 ⊗ₜ MvPolynomial.X j) * inB m :=
  rfl

theorem inR_xl (j : Fin 2) (m : letterCrossing.carrier) :
    inR (letterCrossing.xl j m) = MvPolynomial.X j * inR m :=
  rfl

theorem inR_xr (j : Fin 2) (m : letterCrossing.carrier) :
    inR (letterCrossing.xr j m) = MvPolynomial.X j * inR m :=
  rfl

theorem inR_d (m : letterCrossing.carrier) :
    inR (letterCrossing.d m) = mulMap ℚ 2 (0 : Fin (2 - 1)) (inB m) := by
  have hd : ((Soergel.regular ℚ 2).shift (-1) 1).d = 0 := shift_d_eq_zero _ _ _ rfl
  refine (?_ : inR (letterCrossing.d m) = mulMap ℚ 2 (0 : Fin (2 - 1)) (inB m) +
    (0 : MvPolynomial (Fin 2) ℚ)).trans (add_zero _)
  exact congrArg (mulMap ℚ 2 (0 : Fin (2 - 1)) (inB m) + ·) (LinearMap.congr_fun hd m.2)

/-- The twisted multiplication as a map over `ℚ`. -/
def twistedMulRat :
    MvPolynomial (Fin 2) ℚ ⊗[invariants ℚ 2 (0 : Fin (2 - 1))] MvPolynomial (Fin 2) ℚ →ₗ[ℚ]
      MvPolynomial (Fin 2) ℚ :=
  (twistedMul.restrictScalars ℚ).toLinearMap

theorem twistedMulRat_apply
    (b : MvPolynomial (Fin 2) ℚ ⊗[invariants ℚ 2 (0 : Fin (2 - 1))] MvPolynomial (Fin 2) ℚ) :
    twistedMulRat b = twistedMul b :=
  rfl

/-- The pairing that the twisted multiplication gives on the two factors of the crossing. -/
def twistPairing :
    letterCrossing.carrier →ₗ[ℚ] MvPolynomial (Fin 2) ℚ →ₗ[ℚ] MvPolynomial (Fin 2) ℚ :=
  (LinearMap.mul ℚ (MvPolynomial (Fin 2) ℚ)).compl₁₂ (twistedMulRat ∘ₗ inB)
    (swapVar ℚ 2 (0 : Fin (2 - 1))).toLinearMap

theorem twistPairing_apply (m : letterCrossing.carrier) (y : MvPolynomial (Fin 2) ℚ) :
    twistPairing m y = twistedMul (inB m) * swapVar ℚ 2 (0 : Fin (2 - 1)) y := by
  simp only [twistPairing, LinearMap.compl₁₂_apply, LinearMap.mul_apply', LinearMap.comp_apply,
    twistedMulRat_apply, AlgHom.toLinearMap_apply]

theorem twistPairing_balanced (i : Fin 2) (m : letterCrossing.carrier)
    (y : MvPolynomial (Fin 2) ℚ) :
    twistPairing (letterCrossing.xr i m) y = twistPairing m (MvPolynomial.X i * y) := by
  rw [twistPairing_apply, twistPairing_apply, inB_xr, map_mul, twistedMul_tmul, one_mul, map_mul]
  ring

/-- The twisted multiplication on the crossing. -/
def crossingTwist : crossing.carrier →ₗ[ℚ] MvPolynomial (Fin 2) ℚ :=
  tensorLift letterCrossing (Soergel.regular ℚ 2) twistPairing twistPairing_balanced

theorem crossingTwist_tmul (m : letterCrossing.carrier) (y : MvPolynomial (Fin 2) ℚ) :
    crossingTwist (tmul letterCrossing (Soergel.regular ℚ 2) m y) =
      twistedMul (inB m) * swapVar ℚ 2 (0 : Fin (2 - 1)) y :=
  (rfl : _ = twistPairing m y).trans (twistPairing_apply m y)

theorem crossing_xl_tmul (j : Fin 2) (m : letterCrossing.carrier) (y : MvPolynomial (Fin 2) ℚ) :
    crossing.xl j (tmul letterCrossing (Soergel.regular ℚ 2) m y) =
      tmul letterCrossing (Soergel.regular ℚ 2) (letterCrossing.xl j m) y :=
  rfl

theorem crossing_xr_tmul (j : Fin 2) (m : letterCrossing.carrier) (y : MvPolynomial (Fin 2) ℚ) :
    crossing.xr j (tmul letterCrossing (Soergel.regular ℚ 2) m y) =
      tmul letterCrossing (Soergel.regular ℚ 2) m (MvPolynomial.X j * y) :=
  rfl

theorem crossingTwist_xl (j : Fin 2) (t : crossing.carrier) :
    crossingTwist (crossing.xl j t) = MvPolynomial.X j * crossingTwist t := by
  refine LinearMap.congr_fun (Submodule.linearMap_qext _ (TensorProduct.ext'
    fun m (y : MvPolynomial (Fin 2) ℚ) => ?_) :
      crossingTwist ∘ₗ crossing.xl j =
        LinearMap.mulLeft ℚ (MvPolynomial.X j) ∘ₗ crossingTwist) t
  change crossingTwist (tmul letterCrossing (Soergel.regular ℚ 2) (letterCrossing.xl j m) y) =
    MvPolynomial.X j * crossingTwist (tmul letterCrossing (Soergel.regular ℚ 2) m y)
  rw [crossingTwist_tmul, crossingTwist_tmul, inB_xl, map_mul, twistedMul_tmul, map_one, mul_one,
    mul_assoc]

theorem crossingTwist_xr (j : Fin 2) (t : crossing.carrier) :
    crossingTwist (crossing.xr j t) =
      swapVar ℚ 2 (0 : Fin (2 - 1)) (MvPolynomial.X j) * crossingTwist t := by
  refine LinearMap.congr_fun (Submodule.linearMap_qext _ (TensorProduct.ext'
    fun m (y : MvPolynomial (Fin 2) ℚ) => ?_) :
      crossingTwist ∘ₗ crossing.xr j =
        LinearMap.mulLeft ℚ (swapVar ℚ 2 (0 : Fin (2 - 1)) (MvPolynomial.X j)) ∘ₗ
          crossingTwist) t
  change crossingTwist (crossing.xr j (tmul letterCrossing (Soergel.regular ℚ 2) m y)) =
    swapVar ℚ 2 (0 : Fin (2 - 1)) (MvPolynomial.X j) *
      crossingTwist (tmul letterCrossing (Soergel.regular ℚ 2) m y)
  refine (congrArg crossingTwist (crossing_xr_tmul j m y)).trans
    ((crossingTwist_tmul m (MvPolynomial.X j * y)).trans ?_)
  rw [crossingTwist_tmul, map_mul]
  ring

/-- The constant term of the component in `R`. -/
def crossingValue : crossing.carrier →ₗ[ℚ] ℚ :=
  tensorLift letterCrossing (Soergel.regular ℚ 2)
    ((LinearMap.mul ℚ ℚ).compl₁₂ (cterm.toLinearMap ∘ₗ inR) cterm.toLinearMap)
    fun i m (y : MvPolynomial (Fin 2) ℚ) => by
      change cterm (inR (letterCrossing.xr i m)) * cterm y =
        cterm (inR m) * cterm (MvPolynomial.X i * y)
      rw [inR_xr]
      simp [cterm]

theorem crossingValue_tmul (m : letterCrossing.carrier) (y : MvPolynomial (Fin 2) ℚ) :
    crossingValue (tmul letterCrossing (Soergel.regular ℚ 2) m y) = cterm (inR m) * cterm y :=
  rfl

theorem crossingValue_xl (j : Fin 2) (t : crossing.carrier) :
    crossingValue (crossing.xl j t) = 0 := by
  refine LinearMap.congr_fun (Submodule.linearMap_qext _ (TensorProduct.ext'
    fun m (y : MvPolynomial (Fin 2) ℚ) => ?_) : crossingValue ∘ₗ crossing.xl j = 0) t
  change crossingValue (tmul letterCrossing (Soergel.regular ℚ 2) (letterCrossing.xl j m) y) = 0
  rw [crossingValue_tmul, inR_xl]
  simp [cterm]

theorem crossing_d_tmul (m : letterCrossing.carrier) (y : MvPolynomial (Fin 2) ℚ) :
    crossing.d (tmul letterCrossing (Soergel.regular ℚ 2) m y) =
      tmul letterCrossing (Soergel.regular ℚ 2) (letterCrossing.d m) y +
        tmul letterCrossing (Soergel.regular ℚ 2) (letterCrossing.sign m)
          (0 : MvPolynomial (Fin 2) ℚ) :=
  rfl

theorem crossingValue_d (t : crossing.carrier) :
    crossingValue (crossing.d t) = cterm (crossingTwist t) := by
  refine LinearMap.congr_fun (Submodule.linearMap_qext _ (TensorProduct.ext'
    fun m (y : MvPolynomial (Fin 2) ℚ) => ?_) :
      crossingValue ∘ₗ crossing.d = cterm.toLinearMap ∘ₗ crossingTwist) t
  have hB : ∀ b, cterm (mulMap ℚ 2 (0 : Fin (2 - 1)) b) = cterm (twistedMul b) := fun b => by
    induction b using TensorProduct.induction_on with
    | zero => simp
    | tmul f g => rw [mulMap_tmul, twistedMul_tmul, map_mul, map_mul, cterm_swap]
    | add b c hb hc => rw [map_add, map_add, map_add, map_add, hb, hc]
  change crossingValue (crossing.d (tmul letterCrossing (Soergel.regular ℚ 2) m y)) =
    cterm (crossingTwist (tmul letterCrossing (Soergel.regular ℚ 2) m y))
  rw [crossing_d_tmul, map_add, crossingValue_tmul, crossingValue_tmul, crossingTwist_tmul,
    map_zero, mul_zero, add_zero, inR_d, map_mul, cterm_swap, ← hB]

/-- One positive crossing on two strands closes to the unknot and again has a non-zero class of
degree `(0, 0, 0)`. -/
theorem crossing_unknot_nonzero :
    ∃ z ∈ reducedPiece ℚ 2 [(0, true)] 0 0 0 0, z ≠ 0 := by
  let S : Finset (Fin 2) := Finset.univ.erase 0
  let top : letterCrossing.carrier :=
    ((0 : MvPolynomial (Fin 2) ℚ ⊗[invariants ℚ 2 (0 : Fin (2 - 1))] MvPolynomial (Fin 2) ℚ),
      (1 : MvPolynomial (Fin 2) ℚ))
  let z₀ : crossing.carrier :=
    tmul letterCrossing (Soergel.regular ℚ 2) top (1 : MvPolynomial (Fin 2) ℚ)
  let v : crossing.KoszulCochains S := fun I => if I.1 = ∅ then z₀ else 0
  have hext : ∀ a b : letterCrossing.carrier, inB a = inB b → inR a = inR b → a = b :=
    fun a b h h' => Prod.ext h h'
  have htop : inB top = 0 ∧ inR top = 1 := ⟨rfl, rfl⟩
  have hxr : ∀ j, crossing.theta j z₀ = 0 := fun j => by
    refine sub_eq_zero.mpr
      ((Submodule.Quotient.eq (tensorKer letterCrossing (Soergel.regular ℚ 2))).mpr ?_)
    refine Submodule.subset_span ⟨j, top, (1 : MvPolynomial (Fin 2) ℚ), ?_⟩
    have h : letterCrossing.xr j top = letterCrossing.xl j top :=
      hext _ _ (by rw [inB_xl, inB_xr, htop.1, mul_zero, mul_zero]) (by rw [inR_xl, inR_xr])
    rw [h]
    rfl
  have hker : v ∈ LinearMap.ker (crossing.koszulOn S) := by
    rw [LinearMap.mem_ker, koszulOn, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun i _ => funext fun I => ?_
    change crossing.theta i (crossing.exteriorMul S i v I) = 0
    rw [exteriorMul_apply]
    split
    · rw [map_zsmul]
      change _ • crossing.theta i (if I.1.erase i = ∅ then z₀ else 0) = 0
      split <;> simp [hxr]
    · exact map_zero _
  have hd : crossing.d z₀ = 0 := by
    refine (crossing_d_tmul top 1).trans ?_
    have h0 : letterCrossing.d top = 0 := hext _ _ (by rfl) (by
      rw [inR_d, htop.1, map_zero, map_zero])
    have h1 : ∀ m : letterCrossing.carrier,
        tmul letterCrossing (Soergel.regular ℚ 2) m (0 : MvPolynomial (Fin 2) ℚ) = 0 :=
      fun m => map_zero _
    rw [h0, h1, add_zero]
    exact LinearMap.congr_fun (map_zero _) _
  let c : crossing.HochschildTotal S := Submodule.Quotient.mk ⟨v, hker⟩
  have hc : TwistedAction.basepointD crossing S 0 (Submodule.Quotient.mk c) = 0 := by
    refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
    have h0 : crossing.hochschildDifferential S c = 0 := by
      refine (congrArg Submodule.Quotient.mk (Subtype.ext (funext fun I => ?_) :
        (_ : ↥(LinearMap.ker (crossing.koszulOn S))) = 0)).trans (Submodule.Quotient.mk_zero _)
      change crossing.d (if I.1 = ∅ then z₀ else 0) = 0
      split
      · exact hd
      · exact map_zero _
    exact h0 ▸ Submodule.zero_mem _
  refine ⟨(Submodule.Quotient.mk ⟨Submodule.Quotient.mk c, hc⟩ :
    crossing.BasepointHomology S 0), ?_, ?_⟩
  · have he : Multiplicative.toAdd (Braid.BraidGroup.exponentSum 2
        (Braid.BraidGroup.mk 2 (FreeGroup.mk ([(0, true)] : List (Fin (2 - 1) × Bool))))) = 1 := by
      rw [Braid.BraidGroup.toAdd_exponentSum_mk]
      simp
    refine le_reducedPiece (k := ℚ) [(0, true)] 0 (-1) 0 1 0 0 0 (by rw [he]; norm_num)
      (by norm_num) (by rw [he]; norm_num) ?_
    refine ⟨⟨Submodule.Quotient.mk c, hc⟩,
      ⟨c, ⟨⟨v, hker⟩, (mem_koszulPiece crossing S).mpr fun I => ?_, rfl⟩, rfl⟩, rfl⟩
    change (if I.1 = ∅ then z₀ else 0) ∈ crossing.piece (-1 + 2 * 0) 1 ∧ _
    split
    · refine ⟨?_, fun h => absurd ?_ h⟩
      · have hm : top ∈ (positiveEH ℚ 2 (0 : Fin (2 - 1))).piece (-1) 1 := by
          refine ⟨Submodule.zero_mem _, ?_⟩
          change (1 : MvPolynomial (Fin 2) ℚ) ∈
            (if (1 : ℤ) - 1 = 0 then polyPiece ℚ 2 (-1 - -1) else ⊥)
          simpa using one_mem_polyPiece ℚ 2
        simpa using tmul_mem_piece _ (Soergel.regular ℚ 2) hm
          (m' := (1 : MvPolynomial (Fin 2) ℚ)) (a' := 0) (b' := 0)
          (show (1 : MvPolynomial (Fin 2) ℚ) ∈ (if (0 : ℤ) = 0 then polyPiece ℚ 2 0 else ⊥) by
            rw [if_pos rfl]; exact one_mem_polyPiece ℚ 2)
      · simp [*]
    · exact ⟨zero_mem _, fun _ => if_neg ‹_›⟩
  · intro h
    obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).mp h
    obtain ⟨w₁, rfl⟩ := Submodule.mkQ_surjective _ w
    obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective _ w₁
    obtain ⟨y₁, hy⟩ := (Submodule.Quotient.eq _).mp hw
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y₁
    obtain ⟨ψ, hψ⟩ := (Submodule.Quotient.eq _).mp hy
    let e : {I : Finset (Fin 2) // I ⊆ S} := ⟨∅, Finset.empty_subset _⟩
    have h0 : crossing.koszulOn S ψ e = 0 := by
      rw [koszulOn, LinearMap.sum_apply, Finset.sum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      change crossing.theta i (crossing.exteriorMul S i ψ e) = 0
      rw [exteriorMul_apply, if_neg (Finset.notMem_empty i), map_zero]
    have h1 : crossing.xl 0 (y.1 e) - (crossing.d (u.1 e) - z₀) = 0 :=
      (congrFun hψ e).symm.trans h0
    have hθ : crossing.theta 1 (u.1 e) = 0 := by
      have hK : crossing.koszulOn S =
          crossing.componentwise S (crossing.theta 1) * crossing.exteriorMul S 1 := by
        rw [koszulOn]
        exact Finset.sum_eq_single_of_mem 1 (by decide) fun i hi hne => absurd
          ((by decide : ∀ i : Fin 2, i ∈ Finset.univ.erase (0 : Fin 2) → i = 1) i hi) hne
      have h3 := congrFun ((LinearMap.congr_fun hK u.1).symm.trans (LinearMap.mem_ker.mp u.2))
        ⟨{1}, by decide⟩
      change crossing.theta 1 (crossing.exteriorMul S 1 u.1 ⟨{1}, by decide⟩) = 0 at h3
      rw [exteriorMul_apply, if_pos (Finset.mem_singleton_self _), map_zsmul] at h3
      have hs : koszulSign ({1} : Finset (Fin 2)) 1 = 1 := by
        simp [koszulSign, Finset.filter_singleton]
      rw [hs, one_smul] at h3
      convert h3 using 3
      exact Subtype.ext (by decide)
    have ht : crossingTwist (u.1 e) = 0 := by
      have h2 := congrArg crossingTwist hθ
      change crossingTwist (crossing.xl 1 (u.1 e) - crossing.xr 1 (u.1 e)) = crossingTwist 0 at h2
      rw [map_sub, map_zero, crossingTwist_xl, crossingTwist_xr, ← sub_mul] at h2
      refine (mul_eq_zero.mp h2).resolve_left fun hx => ?_
      rw [sub_eq_zero, swapVar, MvPolynomial.rename_X] at hx
      exact absurd (MvPolynomial.X_injective hx) (by decide)
    have hv : crossingValue z₀ = 1 := by
      refine (crossingValue_tmul top 1).trans ?_
      rw [htop.2, map_one, mul_one]
    have h2 := congrArg crossingValue h1
    rw [map_sub, map_sub, crossingValue_xl, crossingValue_d, ht, map_zero, map_zero, hv] at h2
    norm_num at h2

/-- Over the field with two elements the reduced homology of one positive crossing has just two
elements too, as its closure is the unknot. -/
theorem crossing_zmod_two_pigeonhole :
    ∀ x y z : ReducedHomology (ZMod 2) 2 [(0, true)] 0, x = y ∨ x = z ∨ y = z := by
  intro x y z
  obtain ⟨G, hG⟩ := FurtherTheory.exists_smul_reducedHomology_crossing (k := ZMod 2)
  obtain ⟨a, rfl⟩ := hG x
  obtain ⟨b, rfl⟩ := hG y
  obtain ⟨c, rfl⟩ := hG z
  have h : ∀ a b c : ZMod 2, a = b ∨ a = c ∨ b = c := by decide
  rcases h a b c with h | h | h
  · exact Or.inl (by rw [h])
  · exact Or.inr (Or.inl (by rw [h]))
  · exact Or.inr (Or.inr (by rw [h]))

/-- The `a`-degree has the parity of `n - e - 1`. -/
theorem reducedPiece_eq_bot (w : List (Fin (n - 1) × Bool)) (r : Fin n) (a q t : ℤ)
    (h : Odd (a + n - Multiplicative.toAdd
      (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w))) - 1)) :
    reducedPiece k n w r a q t = ⊥ := by
  refine eq_bot_iff.mpr (iSup_le fun x => iSup_le fun y => iSup_le fun z => iSup_le fun h1 =>
    iSup_le fun h2 => iSup_le fun h3 => ?_)
  obtain ⟨c, hc⟩ := h
  omega

/-- The parts of the homology at a base point are independent and span it, for every complex. -/
theorem basepointPiece_isInternal (M : BimoduleComplex k n) (S : Finset (Fin n)) (r : Fin n) :
    DirectSum.IsInternal fun d : ℤ × ℤ × ℤ => M.basepointPiece S r d.1 d.2.1 d.2.2 :=
  M.isInternal_basepointPiece S r

/-- Reduced homology is the direct sum of its parts of all degrees `(a, q, t)`. -/
theorem reducedPiece_isInternal (w : List (Fin (n - 1) × Bool)) (r : Fin n) :
    DirectSum.IsInternal fun d : ℤ × ℤ × ℤ => reducedPiece k n w r d.1 d.2.1 d.2.2 :=
  isInternal_reducedPiece k n w r

/-- Over a field of characteristic zero the unknot has rank one, in degree `(0, 0, 0)` only. -/
theorem reducedPiece_unknot_finrank (F : Type) [Field F] [CharZero F] (a q t : ℤ) :
    Module.finrank F ↥(reducedPiece F 1 [] 0 a q t) = if (a, q, t) = (0, 0, 0) then 1 else 0 :=
  finrank_reducedPiece_unknot F a q t

/-- Over a field of characteristic zero the right-handed trefoil has rank one in each of the
degrees `(2, -2, 0)`, `(2, 2, 2)` and `(4, 0, 3)`, and zero in the others. -/
theorem reducedPiece_trefoil_finrank (F : Type) [Field F] [CharZero F] (a q t : ℤ) :
    Module.finrank F ↥(reducedPiece F 2 (List.replicate 3 (0, true)) 0 a q t) =
      if (a, q, t) = (2, -2, 0) ∨ (a, q, t) = (2, 2, 2) ∨ (a, q, t) = (4, 0, 3) then 1 else 0 :=
  finrank_reducedPiece_trefoil F a q t

/-- The signed count of the ranks of the parts is the polynomial of the knot. -/
theorem reducedPiece_eulerCharacteristic {m : ℕ} (w : List (Fin (n - 1) × Bool)) (r : Fin n)
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m.succ}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m.succ}
    (hcl : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) K)
    (hL : K.toSphere.Equivalent L) (q : ℤ) :
    ∑ᶠ x : ℤ × ℤ, ((x.2.negOnePow : ℤ) * Module.finrank ℚ ↥(reducedPiece ℚ n w r x.1 q x.2)) •
        (LaurentPolynomial.T x.1 : LaurentPolynomial ℤ) = (Homfly.reducedSeries L).coeff q :=
  finsum_negOnePow_finrank_reducedPiece_eq_reducedSeries w r hcl hL q

/-- Multiplication by the variable, from the polynomial ring in one variable to a shifted copy. -/
def mulXCone : BimoduleComplex ℚ 1 :=
  let R := Soergel.regular ℚ 1
  let B := R.shift (-2) 1
  let f : R.carrier →ₗ[ℚ] B.carrier := (show R.carrier →ₗ[ℚ] B.carrier from R.xl 0)
  BimoduleComplex.cone R B f
    ⟨fun i => LinearMap.ext fun m => R.xl_comm_apply 0 i m,
      fun i => LinearMap.ext fun m => R.xl_xr_comm_apply 0 i m,
      fun a b m hm => by
        show R.xl 0 m ∈ R.piece (a - -2) (b + 1 - 1)
        rw [sub_neg_eq_add, add_sub_cancel_right]
        exact R.xl_mem 0 a b m hm⟩
    (by
      have hB : B.d = 0 := shift_d_eq_zero _ _ _ rfl
      have hR : R.d = 0 := rfl
      rw [hB, hR, LinearMap.zero_comp, LinearMap.comp_zero, add_zero])

/-- The variable is divided out before the homology is taken: the source of multiplication by the
variable gives a class at the base point, although it is no cycle of the complex itself. -/
theorem mulXCone_source_class :
    ∃ z ∈ mulXCone.basepointPiece (Finset.univ.erase 0) 0 0 0 0, z ≠ 0 := by
  let S : Finset (Fin 1) := Finset.univ.erase 0
  have hS : S = ∅ := by decide
  have hK : mulXCone.koszulOn S = 0 := by
    rw [koszulOn, hS]
    exact Finset.sum_empty
  let one : mulXCone.carrier :=
    (show (Soergel.regular ℚ 1).carrier × ((Soergel.regular ℚ 1).shift (-2) 1).carrier from
      ((1 : MvPolynomial (Fin 1) ℚ), (0 : MvPolynomial (Fin 1) ℚ)))
  let tgt : mulXCone.carrier :=
    (show (Soergel.regular ℚ 1).carrier × ((Soergel.regular ℚ 1).shift (-2) 1).carrier from
      ((0 : MvPolynomial (Fin 1) ℚ), (1 : MvPolynomial (Fin 1) ℚ)))
  let v : ↥(LinearMap.ker (mulXCone.koszulOn S)) :=
    ⟨fun _ => one, LinearMap.mem_ker.mpr (LinearMap.congr_fun hK _)⟩
  let c : mulXCone.HochschildTotal S := Submodule.Quotient.mk v
  have hc : TwistedAction.basepointD mulXCone S 0 (Submodule.Quotient.mk c) = 0 := by
    refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨Submodule.Quotient.mk
      ⟨fun _ => tgt,
        LinearMap.mem_ker.mpr (LinearMap.congr_fun hK _)⟩,
      congrArg Submodule.Quotient.mk (Subtype.ext (funext fun I => ?_))⟩
    refine Prod.ext ?_ ?_
    · exact map_zero ((Soergel.regular ℚ 1).xl 0)
    · exact ((congrArg (_ + ·) (map_zero ((Soergel.regular ℚ 1).shift (-2) 1).d)).trans
        (add_zero _)).symm
  refine ⟨Submodule.Quotient.mk ⟨Submodule.Quotient.mk c, hc⟩, ?_, ?_⟩
  · refine ⟨⟨Submodule.Quotient.mk c, hc⟩, ⟨c, ⟨v, (mem_koszulPiece _ _).mpr fun I => ?_, rfl⟩,
      rfl⟩, rfl⟩
    refine ⟨⟨?_, zero_mem _⟩, fun h => absurd ?_ h⟩
    · change (1 : MvPolynomial (Fin 1) ℚ) ∈
        (if (0 : ℤ) = 0 then polyPiece ℚ 1 (0 + 2 * 0) else ⊥)
      simpa using one_mem_polyPiece ℚ 1
    · have : I.1 = ∅ := Finset.subset_empty.mp (hS ▸ I.2)
      simp [this]
  · intro h
    obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).mp h
    obtain ⟨w₁, rfl⟩ := Submodule.mkQ_surjective _ w
    obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective _ w₁
    obtain ⟨y₁, hy⟩ := (Submodule.Quotient.eq _).mp hw
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y₁
    obtain ⟨ψ, hψ⟩ := (Submodule.Quotient.eq _).mp hy
    have h1 := congrArg Prod.fst
      (congrFun (hψ.symm.trans (LinearMap.congr_fun hK ψ)) ⟨∅, Finset.empty_subset _⟩)
    let p : MvPolynomial (Fin 1) ℚ := (y.1 ⟨∅, Finset.empty_subset _⟩).1
    change MvPolynomial.X 0 * p - ((0 : MvPolynomial (Fin 1) ℚ) - 1) = 0 at h1
    refine one_ne_X_mul (0 : Fin 1) (-p) ?_
    linear_combination h1


/-- The operators on reduced homology need not vanish: on two copies of the polynomial ring in one
variable, four apart in internal and two in homological degree, a second homotopy that exchanges
the copies gives a non-zero `F 2`. -/
theorem exists_basepointClass_ne_zero :
    ∃ (M : BimoduleComplex ℚ 1) (T : TwistedAction M 1)
      (hσ : ∀ i, (1 : Equiv.Perm (Fin 1)).SameCycle 0 i),
      T.basepointClass 0 (Finset.Subset.refl (Finset.univ.erase 0)) hσ 2 le_rfl ≠ 0 := by
  let R := Soergel.regular ℚ 1
  let B := R.shift (-4) 2
  have hBd : B.d = 0 := shift_d_eq_zero _ _ _ rfl
  have hf : R.IsHom B 1 (0 : R.carrier →ₗ[ℚ] B.carrier) :=
    ⟨fun _ => by simp, fun _ => by simp, fun _ _ _ _ => Submodule.zero_mem _⟩
  let M := BimoduleComplex.cone R B 0 hf (by simp)
  let U : Module.End ℚ M.carrier :=
    ((show B.carrier →ₗ[ℚ] R.carrier from LinearMap.id) ∘ₗ LinearMap.snd ℚ R.carrier B.carrier).prod
      (0 : R.carrier × B.carrier →ₗ[ℚ] B.carrier)
  let u : ℕ → Module.End ℚ M.carrier := fun l => if l = 2 then U else 0
  have hU : ∀ i, Commute (M.xl i) U ∧ Commute (M.xr i) U := fun i =>
    ⟨LinearMap.ext fun m => Prod.ext rfl (map_zero (B.xl i)),
      LinearMap.ext fun m => Prod.ext rfl (map_zero (B.xr i))⟩
  have hd : M.d = 0 := LinearMap.ext fun m => Prod.ext rfl
    ((zero_add _).trans (LinearMap.congr_fun hBd m.2))
  let T : TwistedAction M 1 :=
    { ξ := fun _ => 0
      u := u
      isTwistedAction :=
        { x_x := fun i j => M.xl_comm i j
          y_y := fun i j => M.xr_comm i j
          x_y := fun i j => M.xl_xr_comm i j
          map_symmetric := map_symmetric_of_perm 1 fun _ => rfl
          x_d := fun i => (M.d_xl i).symm
          y_d := fun i => (M.d_xr i).symm
          x_ξ := fun _ _ => Commute.zero_right _
          y_ξ := fun _ _ => Commute.zero_right _
          x_u := fun i l => by
            dsimp only [u]
            split
            exacts [(hU i).1, Commute.zero_right _]
          y_u := fun i l => by
            dsimp only [u]
            split
            exacts [(hU i).2, Commute.zero_right _]
          u_u := fun l m => by
            dsimp only [u]
            split <;> split
            exacts [Commute.refl _, Commute.zero_right _, Commute.zero_left _, Commute.zero_left _]
          u_ξ := fun _ _ => Commute.zero_right _
          d_d := M.d_comp_d
          ξ_sq := fun _ => mul_zero _
          ξ_ξ := fun _ _ => by simp
          d_ξ := fun i => by
            rw [mul_zero, zero_mul, add_zero, Equiv.Perm.one_apply]
            exact (sub_self _).symm
          u_zero := rfl
          u_eq_zero := fun l hl => absurd hl not_top_lt
          x_deg := fun _ => trivial
          y_deg := fun _ => trivial
          d_deg := trivial
          ξ_deg := fun _ => trivial
          u_deg := fun _ => trivial
          d_u := fun l _ => by simp [hd] }
      hasBidegree_ξ := fun _ => BimoduleComplex.hasBidegree_zero
      hasBidegree_u := fun l => by
        dsimp only [u]
        split
        · subst l
          intro a b m hm
          refine ⟨?_, Submodule.zero_mem _⟩
          have h : m.2 ∈ R.piece (a - -4) (b - 2) := hm.2
          show m.2 ∈ R.piece (a + 2 * ((2 : ℕ) : ℤ)) (b + -2)
          rwa [show a - -4 = a + 2 * ((2 : ℕ) : ℤ) by norm_num] at h
        · exact BimoduleComplex.hasBidegree_zero }
  have hσ : ∀ i, (1 : Equiv.Perm (Fin 1)).SameCycle 0 i := fun i => by rw [Subsingleton.elim 0 i]
  refine ⟨M, T, hσ, fun h => ?_⟩
  let S : Finset (Fin 1) := Finset.univ.erase 0
  have hS : S = ∅ := by decide
  have hK : M.koszulOn S = 0 := by
    rw [koszulOn, hS]
    exact Finset.sum_empty
  have hB : TwistedAction.basepointD M S 0 = 0 := by
    have hd' : M.hochschildDifferential S = 0 := by
      rw [hochschildDifferential]
      convert map_zero (M.hochschildEnd S)
      exact Subtype.ext hd
    refine Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)
    change Submodule.Quotient.mk (M.hochschildDifferential S v) = _
    rw [hd']
    rfl
  let φ : M.KoszulCochains S := fun _ => ((0 : MvPolynomial (Fin 1) ℚ), (1 : MvPolynomial (Fin 1) ℚ))
  let v : ↥(LinearMap.ker (M.koszulOn S)) :=
    ⟨φ, LinearMap.mem_ker.mpr (LinearMap.congr_fun hK φ)⟩
  let z : M.BasepointHomology S 0 := Submodule.Quotient.mk
    ⟨Submodule.Quotient.mk (Submodule.Quotient.mk v),
      LinearMap.mem_ker.mpr (LinearMap.congr_fun hB _)⟩
  have hz := LinearMap.congr_fun h z
  obtain ⟨t, ht⟩ := (Submodule.Quotient.mk_eq_zero _).mp hz
  have h1 := ht.symm.trans (LinearMap.congr_fun hB t)
  obtain ⟨s, hs⟩ := (Submodule.Quotient.mk_eq_zero _).mp h1
  obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ s
  have hs' : TwistedAction.hochschildX M S 0 (Submodule.Quotient.mk w) =
      M.hochschildEnd S ⟨U, T.u_mem_biCentralizer 2⟩ (Submodule.Quotient.mk v) := by
    refine hs.trans ?_
    change (T.hochschildU S 2 + cycleCorrection 1 _ _ 0 2) _ = _
    rw [cycleCorrection, Fintype.card_fin, Nat.sub_self, Finset.range_zero, Finset.sum_empty,
      add_zero]
    rfl
  obtain ⟨c, hc⟩ := (Submodule.Quotient.eq _).mp hs'
  have h2 := congrFun (hc.symm.trans (LinearMap.congr_fun hK c)) ⟨∅, Finset.empty_subset _⟩
  exact one_ne_X_mul (0 : Fin 1) (w.1 ⟨∅, Finset.empty_subset _⟩).1
    (congrArg Prod.fst (sub_eq_zero.mp h2)).symm

/-- The identity between two copies of the polynomial ring in one variable. -/
def identityCone : BimoduleComplex ℚ 1 :=
  let R := Soergel.regular ℚ 1
  let B := R.shift 0 1
  let f : R.carrier →ₗ[ℚ] B.carrier := (show R.carrier →ₗ[ℚ] B.carrier from LinearMap.id)
  BimoduleComplex.cone R B f
    ⟨fun _ => rfl, fun _ => rfl, fun a b m hm => by
      show m ∈ R.piece (a - 0) (b + 1 - 1)
      rwa [sub_zero, add_sub_cancel_right]⟩
    (by
      have hB : B.d = 0 := shift_d_eq_zero _ _ _ rfl
      have hR : R.d = 0 := rfl
      rw [hB, hR, LinearMap.zero_comp, LinearMap.comp_zero, add_zero])

/-- The homology at the base point of an acyclic complex vanishes: only cycles give classes, and
boundaries give zero. -/
theorem identityCone_homology_eq_zero
    (z : identityCone.BasepointHomology (Finset.univ.erase 0) 0) : z = 0 := by
  obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.mkQ_surjective _ z
  obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective _ v
  obtain ⟨φ, rfl⟩ := Submodule.mkQ_surjective _ c
  let S : Finset (Fin 1) := Finset.univ.erase 0
  have hK : identityCone.koszulOn S = 0 := by
    rw [koszulOn, show S = ∅ by decide]
    exact Finset.sum_empty
  have hd : ∀ (m : identityCone.carrier), identityCone.d m =
      ((0 : MvPolynomial (Fin 1) ℚ), (show MvPolynomial (Fin 1) ℚ from m.1)) := fun m =>
    Prod.ext rfl ((congrArg (m.1 + ·) (LinearMap.congr_fun
      (shift_d_eq_zero (Soergel.regular ℚ 1) 0 1 rfl) m.2)).trans (add_zero m.1))
  obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp hv)
  obtain ⟨w', rfl⟩ := Submodule.mkQ_surjective _ w
  obtain ⟨t, ht⟩ := (Submodule.Quotient.eq _).mp hw
  let ψ : identityCone.KoszulCochains S := fun I =>
    ((show MvPolynomial (Fin 1) ℚ from (φ.1 I).2), (0 : MvPolynomial (Fin 1) ℚ))
  refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨Submodule.Quotient.mk (Submodule.Quotient.mk
    ⟨ψ, LinearMap.mem_ker.mpr (LinearMap.congr_fun hK _)⟩), ?_⟩
  refine (Submodule.Quotient.eq _).mpr ⟨Submodule.Quotient.mk
    ⟨fun I => -((show MvPolynomial (Fin 1) ℚ from (w'.1 I).2), (0 : MvPolynomial (Fin 1) ℚ)),
      LinearMap.mem_ker.mpr (LinearMap.congr_fun hK _)⟩, ?_⟩
  refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun I => ?_))
  have h : identityCone.xl 0 (w'.1 I) - identityCone.d (φ.1 I) = 0 :=
    congrFun (ht.symm.trans (LinearMap.congr_fun hK t)) I
  change identityCone.xl 0 (-(_, _)) = identityCone.d (ψ I) - φ.1 I
  rw [hd] at h ⊢
  have h2 : MvPolynomial.X 0 * (show MvPolynomial (Fin 1) ℚ from (w'.1 I).2) -
      (show MvPolynomial (Fin 1) ℚ from (φ.1 I).1) = 0 := congrArg Prod.snd h
  rw [sub_eq_zero] at h2
  refine Prod.ext ?_ ?_
  · change MvPolynomial.X 0 * (-(show MvPolynomial (Fin 1) ℚ from (w'.1 I).2)) =
      (0 : MvPolynomial (Fin 1) ℚ) - (show MvPolynomial (Fin 1) ℚ from (φ.1 I).1)
    rw [mul_neg, h2, zero_sub]
  · change MvPolynomial.X 0 * (-(0 : MvPolynomial (Fin 1) ℚ)) =
      (show MvPolynomial (Fin 1) ℚ from (φ.1 I).2) - (show MvPolynomial (Fin 1) ℚ from (φ.1 I).2)
    rw [neg_zero, mul_zero, sub_self]

/-- With all the variables in `S` the exterior generator of the base point gives a class in
Hochschild degree one on the unknot. -/
theorem unknot_theta_class :
    ∃ z ∈ (Soergel.regular ℚ 1).basepointPiece Finset.univ 0 (-2) 1 0, z ≠ 0 := by
  let φ : (Soergel.regular ℚ 1).KoszulCochains Finset.univ :=
    (Soergel.regular ℚ 1).exteriorMul Finset.univ 0 (unit Finset.univ)
  refine ⟨bcls Finset.univ 0 φ, ⟨_, ⟨_, ⟨⟨φ, LinearMap.congr_fun (koszulOn_regular _) _⟩,
    (mem_koszulPiece _ _).mpr fun I => ?_, rfl⟩, rfl⟩, rfl⟩, bcls_wedge_ne_zero 0⟩
  have hI : I.1 = ∅ ∨ I.1 = {0} := by
    rcases Finset.eq_empty_or_nonempty I.1 with h | ⟨i, hi⟩
    · exact Or.inl h
    · refine Or.inr (Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun j _ => Subsingleton.elim _ _⟩)
      rwa [Subsingleton.elim 0 i]
  change (Soergel.regular ℚ 1).exteriorMul Finset.univ 0 (unit Finset.univ) I ∈
    polyPiece ℚ 1 (-2 + 2 * 1) ∧
      (¬(I.1.card : ℤ) = 1 → (Soergel.regular ℚ 1).exteriorMul Finset.univ 0 (unit Finset.univ) I = 0)
  rw [exteriorMul_apply]
  rcases hI with hI | hI
  · rw [if_neg fun h => Finset.notMem_empty _ (hI ▸ h)]
    exact ⟨zero_mem _, fun _ => rfl⟩
  · refine ⟨?_, fun h => absurd (by rw [hI]; rfl) h⟩
    rw [if_pos (by rw [hI]; exact Finset.mem_singleton_self _)]
    refine zsmul_mem ?_ _
    change (if I.1.erase 0 = ∅ then (1 : MvPolynomial (Fin 1) ℚ) else 0) ∈ _
    rw [if_pos (by rw [hI, Finset.erase_singleton])]
    exact (show (-2 : ℤ) + 2 * 1 = 0 by norm_num) ▸ one_mem_polyPiece ℚ 1

/-- For a single strand there is no correction: `F l` is induced by `u l` itself, with coefficient
plus one. -/
theorem basepointClass_one_strand {M : BimoduleComplex k 1} (T : TwistedAction M 1)
    (hσ : ∀ i, (1 : Equiv.Perm (Fin 1)).SameCycle 0 i) (l : ℕ) (hl : 2 ≤ l)
    (φ ψ : M.KoszulCochains (Finset.univ.erase 0)) (hψ : ψ = fun I => T.u l (φ I))
    (h1) (h2) (h3) (h4) :
    T.basepointClass 0 (Finset.Subset.refl (Finset.univ.erase 0)) hσ l hl
        (Submodule.Quotient.mk ⟨Submodule.Quotient.mk (Submodule.Quotient.mk ⟨φ, h1⟩), h2⟩) =
      Submodule.Quotient.mk ⟨Submodule.Quotient.mk (Submodule.Quotient.mk ⟨ψ, h3⟩), h4⟩ := by
  subst hψ
  refine congrArg Submodule.Quotient.mk (Subtype.ext (congrArg Submodule.Quotient.mk ?_))
  change (T.hochschildU (Finset.univ.erase 0) l + cycleCorrection 1 _ _ 0 l) _ = _
  rw [cycleCorrection, Fintype.card_fin, Nat.sub_self, Finset.range_zero, Finset.sum_empty,
    add_zero]
  rfl

/-- When only the dot-sliding homotopy of the base point is non-zero there is no correction, as
`α ∘ β = id` requires: `F l` is induced by `u l`, whatever the number of strands. -/
theorem basepointClass_of_xi_eq_zero {M : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)}
    (T : TwistedAction M σ) (r : Fin n) (hσ : ∀ i, σ.SameCycle r i)
    (hξ : ∀ i, i ≠ r → T.ξ i = 0) (l : ℕ) (hl : 2 ≤ l)
    (φ ψ : M.KoszulCochains (Finset.univ.erase r)) (hψ : ψ = fun I => T.u l (φ I))
    (h1) (h2) (h3) (h4) :
    T.basepointClass r (Finset.Subset.refl (Finset.univ.erase r)) hσ l hl
        (Submodule.Quotient.mk ⟨Submodule.Quotient.mk (Submodule.Quotient.mk ⟨φ, h1⟩), h2⟩) =
      Submodule.Quotient.mk ⟨Submodule.Quotient.mk (Submodule.Quotient.mk ⟨ψ, h3⟩), h4⟩ := by
  subst hψ
  have hz : ∀ i, i ≠ r → T.hochschildXi (Finset.univ.erase r) i = 0 := fun i hi => by
    rw [TwistedAction.hochschildXi, ← map_zero (M.hochschildEnd (Finset.univ.erase r))]
    exact congrArg _ (Subtype.ext (hξ i hi))
  have hc : σ.IsCycleOn ((Finset.univ : Finset (Fin n)) : Set (Fin n)) :=
    ⟨by simp, fun a _ b _ => (hσ a).symm.trans (hσ b)⟩
  have h0 : T.hochschildClass (Finset.univ.erase r) r l =
      T.hochschildU (Finset.univ.erase r) l := by
    rw [TwistedAction.hochschildClass, cycleCorrection, Finset.sum_eq_zero (fun m _ => ?_),
      add_zero]
    rw [Finset.sum_eq_zero (fun i hi => hz _ fun e => ?_), mul_zero, mul_zero]
    rw [Finset.mem_Ico, Fintype.card_fin] at hi
    have := Nat.le_of_dvd (by omega) ((hc.pow_apply_eq (Finset.mem_univ r)).mp e)
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  refine congrArg Submodule.Quotient.mk (Subtype.ext (congrArg Submodule.Quotient.mk ?_))
  change T.hochschildClass (Finset.univ.erase r) r l _ = _
  rw [h0]
  rfl

/-- For `l = 2` the correction is the sum of the products `ξ i ξ j` of two dot-sliding homotopies
over the pairs with `i` before `j` in the cycle from the base point: `F 2` is induced by
`u 2 + ∑ ξ i ξ j`. -/
theorem basepointClass_two {M : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)}
    (T : TwistedAction M σ) (r : Fin n) (hσ : ∀ i, σ.SameCycle r i)
    (φ ψ : M.KoszulCochains (Finset.univ.erase r))
    (hψ : ψ = fun I => T.u 2 (φ I) + ∑ m ∈ Finset.range (n - 1), ∑ j ∈ Finset.Ico (m + 1) n,
      T.ξ ((σ ^ m) r) (T.ξ ((σ ^ j) r) (φ I)))
    (h1) (h2) (h3) (h4) :
    T.basepointClass r (Finset.Subset.refl (Finset.univ.erase r)) hσ 2 le_rfl
        (Submodule.Quotient.mk ⟨Submodule.Quotient.mk (Submodule.Quotient.mk ⟨φ, h1⟩), h2⟩) =
      Submodule.Quotient.mk ⟨Submodule.Quotient.mk (Submodule.Quotient.mk ⟨ψ, h3⟩), h4⟩ := by
  subst hψ
  refine congrArg Submodule.Quotient.mk (Subtype.ext (congrArg Submodule.Quotient.mk ?_))
  change T.hochschildClass (Finset.univ.erase r) r 2 _ = _
  rw [T.hochschildClass_eq_hochschildEnd]
  refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun I => ?_))
  simp only [cycleCorrection, hThree_two, one_mul, Fintype.card_fin]
  simp [componentwiseCentral, componentwise_apply, Finset.mul_sum]

/-- The operators do not depend on the base point: an isomorphism of the reduced homologies at
two points preserves the degrees and intertwines them. -/
theorem basepointClass_change_basepoint [Algebra ℚ k] (w : List (Fin (n - 1) × Bool))
    (r r' : Fin n)
    (hσ : ∀ i, (Braid.BraidGroup.toPerm n
      (Braid.BraidGroup.mk n (FreeGroup.mk w)))⁻¹.SameCycle r i)
    (hσ' : ∀ i, (Braid.BraidGroup.toPerm n
      (Braid.BraidGroup.mk n (FreeGroup.mk w)))⁻¹.SameCycle r' i) :
    ∃ e : ReducedHomology k n w r ≃ₗ[k] ReducedHomology k n w r',
      (∀ (l : ℕ) (hl : 2 ≤ l) z,
        e ((rouquierAction k n w).basepointClass r (Finset.Subset.refl _) hσ l hl z) =
          (rouquierAction k n w).basepointClass r' (Finset.Subset.refl _) hσ' l hl (e z)) ∧
      ∀ a q t : ℤ, (reducedPiece k n w r a q t).map e.toLinearMap =
        reducedPiece k n w r' a q t :=
  exists_reducedPieceEquiv_of_tautologicalRel k ⟨n, w, fun _ => ()⟩ ⟨n, w, fun _ => ()⟩
    (tautologicalRel_refl k _) r hσ r' hσ'

/-- The operators commute with one another and raise the quantum degree by `2 l` and the
homological degree by `2`, the `a`-degree untouched. -/
theorem basepointClass_laws (w : List (Fin (n - 1) × Bool)) (r : Fin n)
    (hσ : ∀ i, (Braid.BraidGroup.toPerm n
      (Braid.BraidGroup.mk n (FreeGroup.mk w)))⁻¹.SameCycle r i) {l m : ℕ} (hl : 2 ≤ l)
    (hm : 2 ≤ m) :
    (rouquierAction k n w).basepointClass r (Finset.Subset.refl _) hσ l hl ∘ₗ
        (rouquierAction k n w).basepointClass r (Finset.Subset.refl _) hσ m hm =
      (rouquierAction k n w).basepointClass r (Finset.Subset.refl _) hσ m hm ∘ₗ
        (rouquierAction k n w).basepointClass r (Finset.Subset.refl _) hσ l hl ∧
    ∀ a q t : ℤ, ∀ z ∈ reducedPiece k n w r a q t,
      (rouquierAction k n w).basepointClass r (Finset.Subset.refl _) hσ l hl z ∈
        reducedPiece k n w r a (q + 2 * l) (t + 2) :=
  ⟨(rouquierAction k n w).basepointClass_comm _ hσ hl hm,
    fun _ _ _ _ hz => basepointClass_mem_reducedPiece k n w r hσ hl hz⟩

/-- For the right-handed trefoil `F 2` maps the part of degree `(2, -2, 0)` bijectively onto that
of degree `(2, 2, 2)`. -/
theorem trefoil_basepointClass (F : Type) [Field F] [CharZero F]
    (hσ : ∀ i, (Braid.BraidGroup.toPerm 2 (Braid.BraidGroup.mk 2
      (FreeGroup.mk (List.replicate 3 ((0 : Fin (2 - 1)), true)))))⁻¹.SameCycle 0 i) :
    Set.BijOn
        ((rouquierAction F 2 (List.replicate 3 (0, true))).basepointClass 0
          (Finset.Subset.refl _) hσ 2 le_rfl)
        (reducedPiece F 2 (List.replicate 3 (0, true)) 0 2 (-2) 0)
        (reducedPiece F 2 (List.replicate 3 (0, true)) 0 2 2 2) ∧
      ∃ z ∈ reducedPiece F 2 (List.replicate 3 (0, true)) 0 2 (-2) 0,
        (rouquierAction F 2 (List.replicate 3 (0, true))).basepointClass 0
          (Finset.Subset.refl _) hσ 2 le_rfl z ≠ 0 :=
  ⟨bijOn_basepointClass_trefoil hσ,
    let ⟨z, hz, _, h⟩ := exists_basepointClass_trefoil_ne_zero hσ
    ⟨z, hz, h⟩⟩

/-- The y-ified homology of a knot modulo `x` and `y` is the homology at the base point, and the
tautological operators become the operators there. -/
theorem basepointClass_eq_tautological [Algebra ℚ k] (w : List (Fin (n - 1) × Bool)) (r : Fin n)
    (hσ : ∀ i, (Braid.BraidGroup.toPerm n
      (Braid.BraidGroup.mk n (FreeGroup.mk w)))⁻¹.SameCycle r i) :
    let T := rouquierAction k n w
    ∃ e : (T.YifiedHomology ⧸ LinearMap.range (T.xAct r) ⊔
        LinearMap.range (T.yAct (Quotient.mk _ r))) ≃ₗ[k]
          (rouquierEH k n w).BasepointHomology Finset.univ r,
      (∀ a j b : ℤ, ((T.homologyPiece a j b).map (LinearMap.range (T.xAct r) ⊔
          LinearMap.range (T.yAct (Quotient.mk _ r))).mkQ).map e.toLinearMap =
        (rouquierEH k n w).basepointPiece Finset.univ r a j b) ∧
      ∀ (l : ℕ) (hl : 2 ≤ l) (z : T.YifiedHomology),
        e (Submodule.mkQ _ (T.tautologicalHomology (fun _ => r)
            (TwistedAction.mk_eq_of_forall_sameCycle hσ) l z)) =
          T.basepointClass r (Finset.erase_subset _ _) hσ l hl (e (Submodule.mkQ _ z)) := by
  intro T
  obtain ⟨e, h1, h2, -⟩ := exists_quotientEquiv_basepointHomology_rouquier (k := k) n w r hσ
  exact ⟨e, h1, h2⟩

open Polynomial DualNumber in
/-- The triply graded homology is reduced homology times the polynomials in the variable `x` and the
exterior generator `θ` of the base point: as a module over these, and in every degree, where `x` has
degree `(2, 0, 0)` and `θ` has degree `(-2, 1, 0)`. -/
theorem exists_tensorEquiv_reducedHomology (w : List (Fin (n - 1) × Bool)) (r : Fin n) :
    let M := rouquierEH k n w
    let H := FurtherTheory.homologyPiece M Finset.univ
    ∃ E : k[ε][X] ⊗[k] ReducedHomology k n w r ≃ₗ[k]
        OperatorHomology (M.hochschildDifferential Finset.univ),
      (∀ p z, E ((X * p) ⊗ₜ z) = FurtherTheory.homologyX M Finset.univ r (E (p ⊗ₜ z))) ∧
      (∀ p z, E ((C ε * p) ⊗ₜ z) = FurtherTheory.homologyTheta M Finset.univ r (E (p ⊗ₜ z))) ∧
      ∀ (a j b : ℤ) (m : ℕ), ∀ z ∈ M.basepointPiece (Finset.univ.erase r) r a j b,
        E ((X ^ m : k[ε][X]) ⊗ₜ z) ∈ H (a + 2 * m) j b ∧
          E ((C ε * X ^ m : k[ε][X]) ⊗ₜ z) ∈ H (a + 2 * m - 2) (j + 1) b :=
  FurtherTheory.exists_tensorReducedEquiv k n w r

/-- So the triply graded homology of one degree consists of the polynomials in `x`, and of their
multiples by `θ`, with coefficients in reduced homology of the degrees that this forces. -/
theorem nonempty_HHH_equiv_reducedHomology (w : List (Fin (n - 1) × Bool)) (r : Fin n)
    (a j b : ℤ) :
    let P := (rouquierEH k n w).basepointPiece (Finset.univ.erase r) r
    Nonempty (HHH (rouquierEH k n w) a j b ≃ₗ[k]
      ↥(Finsupp.submodule fun m : ℕ => P (a - 2 * m) j b) ×
        ↥(Finsupp.submodule fun m : ℕ => P (a + 2 - 2 * m) (j - 1) b)) :=
  FurtherTheory.nonempty_HHH_equiv_reducedHomology k n w r a j b

/-- For a knot the `a`-degree and the quantum degree are even. -/
theorem even_of_reducedPiece_ne_bot (w : List (Fin (n - 1) × Bool)) (r : Fin n)
    (hσ : ∀ i, (Braid.BraidGroup.toPerm n
      (Braid.BraidGroup.mk n (FreeGroup.mk w)))⁻¹.SameCycle r i) (a q t : ℤ)
    (h : reducedPiece k n w r a q t ≠ ⊥) : Even a ∧ Even q := by
  refine ⟨Int.not_odd_iff_even.mp fun ha => h (reducedPiece_eq_bot w r a q t ?_),
    Int.not_odd_iff_even.mp fun hq => h (reducedPiece_eq_bot_of_odd n w r hσ a q t hq)⟩
  have he := FurtherTheory.even_exponentSum_add_one hσ
  rw [Int.even_iff] at he
  rw [Int.odd_iff] at ha ⊢
  omega

/-- A non-zero part of the unlink has homological degree zero, the Hochschild degree of a product
of exterior generators and an even polynomial degree that is not negative. -/
theorem basepointPiece_regular_eq_bot (S : Finset (Fin n)) (r : Fin n) {x y z : ℤ}
    (h : z ≠ 0 ∨ y < 0 ∨ S.card < y ∨ x + 2 * y < 0 ∨ Odd (x + 2 * y)) :
    (Soergel.regular k n).basepointPiece S r x y z = ⊥ := by
  have hK : (Soergel.regular k n).koszulPiece S x y z = ⊥ := by
    refine eq_bot_iff.mpr fun φ hφ => (Submodule.mem_bot k).mpr (funext fun I => ?_)
    obtain ⟨h1, h2⟩ := (mem_koszulPiece _ _).mp hφ I
    by_cases hy : (I.1.card : ℤ) = y
    · have hc := Finset.card_le_card I.2
      have hp : (Soergel.regular k n).piece (x + 2 * y) z = ⊥ := by
        show (if z = 0 then polyPiece k n (x + 2 * y) else ⊥) = ⊥
        split_ifs with hz
        · rcases h with h | h | h | h | h
          · exact absurd hz h
          · omega
          · omega
          · exact polyPiece_eq_bot_of_neg k n h
          · exact polyPiece_eq_bot_of_odd k n h
        · rfl
      exact (Submodule.mem_bot k).mp (hp.le h1)
    · exact h2 hy
  refine eq_bot_iff.mpr ?_
  rintro _ ⟨v, ⟨u, ⟨⟨φ, hφ⟩, hφ', rfl⟩, hv⟩, rfl⟩
  obtain rfl : φ = 0 := (Submodule.mem_bot k).mp (hK.le hφ')
  obtain rfl : v = 0 := Subtype.ext (hv.symm.trans ((congrArg _ (map_zero _)).trans (map_zero _)))
  exact (Submodule.mem_bot k).mpr (map_zero _)

theorem X_pow_mem_polyPiece (i : Fin n) (N : ℕ) :
    (MvPolynomial.X i ^ N : MvPolynomial (Fin n) k) ∈ polyPiece k n (2 * N) := by
  induction N with
  | zero => simpa using one_mem_polyPiece k n
  | succ N ih =>
    rw [pow_succ, show (2 * (N + 1 : ℕ) : ℤ) = 2 * N + 2 by push_cast; ring]
    exact mul_mem_polyPiece k n _ _ _ _ ih (X_mem_polyPiece k n i)

/-- The unlink of two components is `a⁻¹ q (1 + a² t) / (1 - q²)`: the other strand has a variable
of degree `q²` and an exterior generator of degree `a² t`. -/
theorem unlink_reducedPiece (a q t : ℤ) :
    reducedPiece ℚ 2 [] 0 a q t ≠ ⊥ ↔
      ((a = -1 ∧ t = 0) ∨ (a = 1 ∧ t = 1)) ∧ ∃ N : ℕ, q = 2 * N + 1 := by
  have he : Multiplicative.toAdd (Braid.BraidGroup.exponentSum 2
      (Braid.BraidGroup.mk 2 (FreeGroup.mk ([] : List (Fin (2 - 1) × Bool))))) = 0 := by
    rw [Braid.BraidGroup.toAdd_exponentSum_mk]
    simp
  have hS : (Finset.univ.erase (0 : Fin 2)).card = 1 := rfl
  constructor
  · intro hne
    obtain ⟨m, rfl⟩ : ∃ m : ℤ, 2 * m - 1 = a := by
      by_contra! hno
      exact hne (reducedPiece_eq_bot_of_parity 0 he fun j => by
        have := hno j
        push_cast
        omega)
    rw [reducedPiece_eq_basepointPiece 0 he (j := m) (a' := q - 2 * m - 1) (b := m - t)
      (by push_cast; ring) (by push_cast; ring) (by ring)] at hne
    have h := mt (basepointPiece_regular_eq_bot (k := ℚ) (Finset.univ.erase (0 : Fin 2)) 0) hne
    push Not at h
    obtain ⟨hz, h0, h1, h2, h3⟩ := h
    rw [hS] at h1
    obtain ⟨c, hc⟩ := Int.not_odd_iff_even.mp h3
    push_cast at h1
    exact ⟨by omega, c.toNat, by omega⟩
  · rintro ⟨ht, N, rfl⟩ hbot
    obtain rfl : a = 2 * t - 1 := by omega
    let S : Finset (Fin 2) := Finset.univ.erase 0
    let φ : (Soergel.regular ℚ 2).KoszulCochains S := fun I =>
      if (I.1.card : ℤ) = t then (MvPolynomial.X 1 ^ N : MvPolynomial (Fin 2) ℚ) else
        (0 : MvPolynomial (Fin 2) ℚ)
    rw [reducedPiece_eq_basepointPiece 0 he (j := t) (a' := 2 * N - 2 * t) (b := 0)
      (by push_cast; ring) (by push_cast; ring) (by ring)] at hbot
    have hmem : (bcls S (0 : Fin 2) φ : (Soergel.regular ℚ 2).BasepointHomology S 0) ∈
        (Soergel.regular ℚ 2).basepointPiece S 0 (2 * N - 2 * t) t 0 := by
      refine ⟨⟨_, LinearMap.mem_ker.mpr (LinearMap.congr_fun (basepointD_regular _ _) _)⟩,
        ⟨hcls S φ, ⟨⟨_, LinearMap.mem_ker.mpr (LinearMap.congr_fun (koszulOn_regular _) _)⟩,
          (mem_koszulPiece _ _).mpr fun I => ?_, rfl⟩, rfl⟩, rfl⟩
      change (if (I.1.card : ℤ) = t then (MvPolynomial.X 1 ^ N : MvPolynomial (Fin 2) ℚ) else 0) ∈
        polyPiece ℚ 2 (2 * N - 2 * t + 2 * t) ∧ _
      rw [sub_add_cancel]
      split
      · exact ⟨X_pow_mem_polyPiece 1 N, fun h => absurd ‹_› h⟩
      · exact ⟨zero_mem _, fun _ => if_neg ‹_›⟩
    obtain ⟨ψ, hψ⟩ := eq_X_mul_of_bcls_eq_zero S 0 φ ((Submodule.mem_bot ℚ).mp (hbot.le hmem))
    obtain ⟨I, hI⟩ : ∃ I : {I : Finset (Fin 2) // I ⊆ S}, (I.1.card : ℤ) = t := by
      rcases ht with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact ⟨⟨∅, Finset.empty_subset _⟩, rfl⟩
      · exact ⟨⟨{1}, by decide⟩, rfl⟩
    have h1 := congrArg (MvPolynomial.eval ![(0 : ℚ), 1]) ((if_pos hI).symm.trans (hψ I))
    let p : MvPolynomial (Fin 2) ℚ := ψ I
    change MvPolynomial.eval ![(0 : ℚ), 1] (MvPolynomial.X 1 ^ N) =
      MvPolynomial.eval ![(0 : ℚ), 1] (MvPolynomial.X 0 * p) at h1
    simp at h1

open Classical in
/-- The torus knot `T(2, 2 s + 1)` has the classes `a ^ (2 s) q ^ (4 l - 2 s) t ^ (2 l)` for `l ≤ s`
and `a ^ (2 s + 2) q ^ (4 l - 2 s + 2) t ^ (2 l + 3)` for `l < s`. -/
theorem torusKnot_reducedPiece (F : Type) [Field F] [CharZero F] (s : ℕ) (a q t : ℤ) :
    Module.finrank F ↥(reducedPiece F 2 (List.replicate (2 * s + 1) (0, true)) 0 a q t) =
      if (a = 2 * s ∧ ∃ l ≤ s, q = 4 * l - 2 * s ∧ t = 2 * l) ∨
        (a = 2 * s + 2 ∧ ∃ l < s, q = 4 * l - 2 * s + 2 ∧ t = 2 * l + 3) then 1 else 0 :=
  FurtherNotions.finrank_reducedPiece_replicate_odd F s a q t

/-- The parts are invariants of the knot: for two braid words closing to one knot an isomorphism of
the reduced homologies preserves them all. -/
theorem reducedPiece_invariant (F : Type) [Field F] [CharZero F] {n n' : ℕ}
    (w : List (Fin (n - 1) × Bool)) (w' : List (Fin (n' - 1) × Bool))
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hL : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) L)
    (hL' : Braid.IsClosure (Braid.BraidGroup.mk n' (FreeGroup.mk w')) L) (r : Fin n) (r' : Fin n') :
    ∃ e : ReducedHomology F n w r ≃ₗ[F] ReducedHomology F n' w' r', ∀ a q t : ℤ,
      (reducedPiece F n w r a q t).map e.toLinearMap = reducedPiece F n' w' r' a q t := by
  obtain ⟨e, -, he⟩ := exists_reducedPieceEquiv_of_tautologicalRel F _ _
    (tautologicalRel_of_isClosure F hL hL') r
    (fun i => Braid.strandPerm_eq_toPerm_inv _ ▸ hL.sameCycle_strandPerm r i) r'
    (fun i => Braid.strandPerm_eq_toPerm_inv _ ▸ hL'.sameCycle_strandPerm r' i)
  exact ⟨e, he⟩

/-- One crossing of either sign closes to the unknot, so it has rank one in degree `(0, 0, 0)`
only. -/
theorem crossing_reducedPiece (F : Type) [Field F] [CharZero F] (b : Bool) (a q t : ℤ) :
    Module.finrank F ↥(reducedPiece F 2 [(0, b)] 0 a q t) =
      if (a, q, t) = (0, 0, 0) then 1 else 0 := by
  obtain ⟨e, he⟩ := reducedPiece_invariant F [(0, b)] [] Knot.unknot
    (Braid.ClosedBraid.isClosure_mk_singleton_unknot b) Braid.ClosedBraid.isClosure_one_unknot 0 0
  rw [← reducedPiece_unknot_finrank F a q t, ← he a q t]
  exact (e.submoduleMap _).finrank_eq

/-- For a knot the parts of degrees `(a, q, t)` and `(a, -q, t - q)` are isomorphic: this is the
symmetry of reduced homology. -/
theorem reducedPiece_equiv_neg (F : Type) [Field F] [CharZero F]
    (w : List (Fin (n - 1) × Bool)) (r : Fin n)
    (hσ : ∀ i, (Braid.BraidGroup.toPerm n
      (Braid.BraidGroup.mk n (FreeGroup.mk w)))⁻¹.SameCycle r i) (a q t : ℤ) :
    Nonempty (↥(reducedPiece F n w r a q t) ≃ₗ[F] ↥(reducedPiece F n w r a (-q) (t - q))) :=
  nonempty_reducedPiece_equiv_neg
    (isLefschetz_basepointClass w r hσ (isLefschetz_rouquierAction F n w)) hσ a q t

/-- The braid word `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` of the figure-eight knot. -/
def figureEightLetters : List (Fin (3 - 1) × Bool) := [(0, true), (1, false), (0, true), (1, false)]

theorem homflyPT_figureEightLetters :
    LinkPoly.homflyPT (Braid.closureDiagram figureEightLetters)
        (Braid.closureOrientation figureEightLetters) =
      LaurentPolynomial.C (LaurentPolynomial.T (-2)) - 1 +
        LaurentPolynomial.C (LaurentPolynomial.T 2) - LaurentPolynomial.T 2 := by
  have hl : LinkPoly.skeinTemplateLeaves (Braid.closureDiagram figureEightLetters)
      (Braid.closureOrientation figureEightLetters) [] =
        [(0, 0, 0, 1), (1, 0, 1, 2), (1, 1, -1, 2), (2, 1, 0, 1)] := by decide
  rw [LinkPoly.homflyPT, LinkPoly.skeinTemplateSum, hl]
  exact LaurentList.sum_terms_eq (m := [(-2, 0, 1), (0, 0, -1), (2, 0, 1), (0, 2, -1)])
    (-1) 1 (-1) (-1) (fun c => c - 1) (by simp) (by decide)
    (by simp [LaurentList.interp, LaurentList.mono_eq]; ring)

theorem isClosure_figureEightLetters :
    Braid.IsClosure (Braid.BraidGroup.mk 3 (FreeGroup.mk figureEightLetters)) Knot.figureEight := by
  rw [figureEightLetters, Braid.ClosedBraid.mk_figureEightWord]
  exact Braid.ClosedBraid.isClosure_figureEight

theorem sameCycle_figureEightLetters (i : Fin 3) : (Braid.BraidGroup.toPerm 3
    (Braid.BraidGroup.mk 3 (FreeGroup.mk figureEightLetters)))⁻¹.SameCycle 0 i :=
  Braid.strandPerm_eq_toPerm_inv _ ▸ isClosure_figureEightLetters.sameCycle_strandPerm 0 i

/-- For the figure-eight knot the parts of `a`-degree `0` occur in both parities of the
homological degree: an odd one in quantum degree `2`, an even one in quantum degree `0`. -/
theorem figureEight_both_parities :
    (∃ t : ℤ, Odd t ∧ reducedPiece ℚ 3 figureEightLetters 0 0 2 t ≠ ⊥) ∧
      ∃ t : ℤ, Even t ∧ reducedPiece ℚ 3 figureEightLetters 0 0 0 t ≠ ⊥ := by
  classical
  have hcl := isClosure_figureEightLetters
  let u : (LaurentSeries (LaurentPolynomial ℤ))ˣ := -Homfly.qInvSubQ
  have hu : (u : LaurentSeries (LaurentPolynomial ℤ)) =
      HahnSeries.single 1 1 - HahnSeries.single (-1) 1 := by
    show -Homfly.qInvSubQ.val = _
    exact neg_sub _ _
  have hval : ∀ q : ℤ, (LaurentPolynomial.eval₂ HahnSeries.C u
      (LinkPoly.homflyPT (Braid.closureDiagram figureEightLetters)
        (Braid.closureOrientation figureEightLetters))).coeff q =
      (HahnSeries.C (LaurentPolynomial.T (-2) + 1 + LaurentPolynomial.T 2 :
          LaurentPolynomial ℤ) - HahnSeries.single 2 1 - HahnSeries.single (-2) 1 :
        LaurentSeries (LaurentPolynomial ℤ)).coeff q := fun q => by
    have h2 : ((u ^ (2 : ℤ) : (LaurentSeries (LaurentPolynomial ℤ))ˣ) :
        LaurentSeries (LaurentPolynomial ℤ)) =
        HahnSeries.single 2 1 - 2 + HahnSeries.single (-2) 1 := by
      rw [zpow_two, Units.val_mul, hu]
      simp only [sub_mul, mul_sub, HahnSeries.single_mul_single, one_mul]
      norm_num
      ring
    rw [homflyPT_figureEightLetters]
    simp only [map_sub, map_add, map_one, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, h2]
    congr 1
    ring
  -- the signed count of the ranks in `a`-degree `0` is `1` in quantum degree `0`, `-1` in degree `2`
  have key : ∀ q : ℤ, ∀ c : ℤ, (Soergel.negInvert ((HahnSeries.C (LaurentPolynomial.T (-2) + 1 +
      LaurentPolynomial.T 2 : LaurentPolynomial ℤ) - HahnSeries.single 2 1 -
        HahnSeries.single (-2) 1 : LaurentSeries (LaurentPolynomial ℤ)).coeff q)).coeff 0 = c →
      c ≠ 0 → ∃ t : ℤ, 0 < (t.negOnePow : ℤ) * c ∧
        reducedPiece ℚ 3 figureEightLetters 0 0 q t ≠ ⊥ := by
    intro q c hc hc0
    rw [← hval, ← Homfly.coeff_reducedSeries_eq_negInvert hcl
      (Knot.Link.Equivalent.refl _) hu,
      ← finsum_negOnePow_finrank_reducedPiece_eq_reducedSeries figureEightLetters 0 hcl
      (Knot.Link.Equivalent.refl _) q] at hc
    by_contra hno
    simp only [not_exists, not_and, not_ne_iff] at hno
    set F : ℤ × ℤ → LaurentPolynomial ℤ := fun x => ((x.2.negOnePow : ℤ) *
      Module.finrank ℚ ↥(reducedPiece ℚ 3 figureEightLetters 0 x.1 q x.2)) •
        LaurentPolynomial.T x.1 with hF
    by_cases hfin : (Function.support F).Finite
    · rw [finsum_eq_sum_of_support_subset F (s := hfin.toFinset) (by simp),
        AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hc
      have hle : ∀ x ∈ hfin.toFinset, (F x).coeff 0 * c ≤ 0 := fun x _ => by
        rw [hF]
        simp only [zsmul_eq_mul]
        by_cases hx : x.1 = 0
        · by_cases hs : 0 < (x.2.negOnePow : ℤ) * c
          · rw [hx, hno _ hs]
            simp
          · rw [hx, LaurentPolynomial.T_zero, mul_one, ← map_intCast (LaurentPolynomial.C : ℤ →+* LaurentPolynomial ℤ),
              ← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.coeff_single,
              Finsupp.single_eq_same]
            push_cast
            nlinarith [not_lt.mp hs, Int.natCast_nonneg
              (Module.finrank ℚ ↥(reducedPiece ℚ 3 figureEightLetters 0 0 q x.2))]
        · rw [← map_intCast (LaurentPolynomial.C : ℤ →+* LaurentPolynomial ℤ), ← LaurentPolynomial.single_eq_C_mul_T,
            AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (Ne.symm hx), zero_mul]
      have h := Finset.sum_nonpos hle
      rw [← Finset.sum_mul, hc] at h
      nlinarith [mul_self_pos.mpr hc0]
    · rw [finsum_of_infinite_support hfin] at hc
      exact hc0 (hc.symm.trans (by simp))
  have hT : ∀ m : ℤ, (LaurentPolynomial.T m : LaurentPolynomial ℤ).coeff 0 = if m = 0 then 1 else 0 :=
    fun m => (congrArg (fun f => f 0) (AddMonoidAlgebra.coeff_single m (1 : ℤ))).trans
      Finsupp.single_apply
  refine ⟨?_, ?_⟩
  · obtain ⟨t, ht, hne⟩ := key 2 (-1) (by
      rw [HahnSeries.C_apply]
      simp [-LaurentPolynomial.single_eq_C_mul_T]) (by norm_num)
    refine ⟨t, Int.not_even_iff_odd.mp fun he => ?_, hne⟩
    rw [Int.negOnePow_even t he] at ht
    simp at ht
  · obtain ⟨t, ht, hne⟩ := key 0 1 (by
      simp [Soergel.negInvert_T, hT]) (by norm_num)
    refine ⟨t, Int.not_odd_iff_even.mp fun ho => ?_, hne⟩
    rw [Int.negOnePow_odd t ho] at ht
    simp at ht

/-- So the parts of `a`-degree `2 a`, quantum degree `2 (i - j)` and homological degree `a - 2 j`
alone do not decompose the homology of the figure-eight knot. -/
theorem figureEight_not_isInternal : ¬DirectSum.IsInternal fun d : ℤ × ℤ × ℤ =>
    reducedPiece ℚ 3 figureEightLetters 0 (2 * d.1) (2 * (d.2.1 - d.2.2)) (d.1 - 2 * d.2.2) := by
  intro hI
  obtain ⟨t, ⟨c, rfl⟩, hne⟩ := figureEight_both_parities.1
  refine hne (eq_bot_iff.mpr fun x hx => ?_)
  suffices hle : ⊤ ≤ ⨆ (e : ℤ × ℤ × ℤ) (_ : e ≠ (0, 2, 2 * c + 1)),
      reducedPiece ℚ 3 figureEightLetters 0 e.1 e.2.1 e.2.2 from
    Submodule.disjoint_def.mp
      ((isInternal_reducedPiece ℚ 3 figureEightLetters 0).submodule_iSupIndep (0, 2, 2 * c + 1))
      x hx (hle Submodule.mem_top)
  rw [← hI.submodule_iSup_eq_top]
  refine iSup_le fun d => le_iSup₂_of_le (2 * d.1, 2 * (d.2.1 - d.2.2), d.1 - 2 * d.2.2)
    (fun he => ?_) le_rfl
  simp only [Prod.mk.injEq] at he
  omega

/-- In these degrees `(1 - q²) P = (1 + a² t) P'` for the Poincaré series `P` of the triply graded
homology and `P'` of reduced homology: the unknot has `P = (1 + a² t) / (1 - q²)`. -/
theorem finrank_HHH_sub_eq (F : Type) [Field F] [CharZero F] (w : List (Fin (n - 1) × Bool))
    (r : Fin n) {e x y z a q t : ℤ}
    (he : Multiplicative.toAdd
      (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w))) = e)
    (ha : 2 * y - n + e + 1 = a) (hq : x + 2 * y + n - 1 = q) (ht : y - z + e = t) :
    (Module.finrank F (HHH (rouquierEH F n w) x y z) : ℤ) -
        Module.finrank F (HHH (rouquierEH F n w) (x - 2) y z) =
      Module.finrank F ↥(reducedPiece F n w r a q t) +
        Module.finrank F ↥(reducedPiece F n w r (a - 2) q (t - 1)) := by
  rw [reducedPiece_eq_basepointPiece r he ha hq ht,
    reducedPiece_eq_basepointPiece r he (a' := x + 2) (j := y - 1) (b := z) (by omega) (by omega)
      (by omega),
    (HHH.equivTripleHomology _ x y z).finrank_eq, (HHH.equivTripleHomology _ (x - 2) y z).finrank_eq,
    show x - 2 + 2 * y = x + 2 * y - 2 by ring]
  exact finrank_basepointPiece_sub_eq w r x y z

/-- The unit of the unknot also gives a class when the exterior generator of the base point is
kept: the two actions of the variable cancel on it. -/
theorem unknot_unit_class :
    ∃ z ∈ (Soergel.regular ℚ 1).basepointPiece Finset.univ 0 0 0 0, z ≠ 0 := by
  refine ⟨bcls Finset.univ 0 (unit Finset.univ),
    ⟨_, ⟨_, ⟨⟨unit Finset.univ, LinearMap.congr_fun (koszulOn_regular _) _⟩,
      (mem_koszulPiece _ _).mpr fun I => ?_, rfl⟩, rfl⟩, rfl⟩, bcls_unit_ne_zero _ _⟩
  change (if I.1 = ∅ then (1 : MvPolynomial (Fin 1) ℚ) else 0) ∈ polyPiece ℚ 1 (0 + 2 * 0) ∧ _
  split
  · refine ⟨by simpa using one_mem_polyPiece ℚ 1, fun h => absurd ?_ h⟩
    simp [*]
  · exact ⟨zero_mem _, fun _ => if_neg ‹_›⟩

/-- The variable of the other strand is not divided out: it gives a class of internal degree two. -/
theorem unlink_other_variable_class :
    ∃ z ∈ (Soergel.regular ℚ 2).basepointPiece (Finset.univ.erase 0) 0 2 0 0, z ≠ 0 := by
  let φ : (Soergel.regular ℚ 2).KoszulCochains (Finset.univ.erase 0) := fun I =>
    if I.1 = ∅ then (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) else (0 : MvPolynomial (Fin 2) ℚ)
  refine ⟨bcls _ 0 φ,
    ⟨_, ⟨_, ⟨⟨φ, LinearMap.congr_fun (koszulOn_regular _) _⟩,
      (mem_koszulPiece _ _).mpr fun I => ?_, rfl⟩, rfl⟩, rfl⟩, fun h => ?_⟩
  · change (if I.1 = ∅ then (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) else 0) ∈
      polyPiece ℚ 2 (2 + 2 * 0) ∧ _
    split
    · refine ⟨by simpa using X_mem_polyPiece ℚ 2 1, fun h => absurd ?_ h⟩
      simp [*]
    · exact ⟨zero_mem _, fun _ => if_neg ‹_›⟩
  · obtain ⟨ψ, hψ⟩ := eq_X_mul_of_bcls_eq_zero _ 0 φ h
    have h1 := congrArg (MvPolynomial.eval ![(0 : ℚ), 1])
      ((if_pos rfl).symm.trans (hψ ⟨∅, Finset.empty_subset _⟩))
    let p : MvPolynomial (Fin 2) ℚ := ψ ⟨∅, Finset.empty_subset _⟩
    change MvPolynomial.eval ![(0 : ℚ), 1] (MvPolynomial.X 1) =
      MvPolynomial.eval ![(0 : ℚ), 1] (MvPolynomial.X 0 * p) at h1
    simp at h1

/-- Multiplication by the first of two variables. -/
def mulFirstCone : BimoduleComplex ℚ 2 :=
  let R := Soergel.regular ℚ 2
  let B := R.shift (-2) 1
  let f : R.carrier →ₗ[ℚ] B.carrier := (show R.carrier →ₗ[ℚ] B.carrier from R.xl 0)
  BimoduleComplex.cone R B f
    ⟨fun i => LinearMap.ext fun m => R.xl_comm_apply 0 i m,
      fun i => LinearMap.ext fun m => R.xl_xr_comm_apply 0 i m,
      fun a b m hm => by
        show R.xl 0 m ∈ R.piece (a - -2) (b + 1 - 1)
        rw [sub_neg_eq_add, add_sub_cancel_right]
        exact R.xl_mem 0 a b m hm⟩
    (by
      have hB : B.d = 0 := shift_d_eq_zero _ _ _ rfl
      have hR : R.d = 0 := rfl
      rw [hB, hR, LinearMap.zero_comp, LinearMap.comp_zero, add_zero])

/-- It is the variable of the base point alone that is divided out: for two variables the source
of multiplication by it is a class at the base point. -/
theorem mulFirstCone_source_class :
    ∃ z ∈ mulFirstCone.basepointPiece ∅ 0 0 0 0, z ≠ 0 := by
  have hK : mulFirstCone.koszulOn ∅ = 0 := Finset.sum_empty
  let one : mulFirstCone.carrier :=
    (show (Soergel.regular ℚ 2).carrier × ((Soergel.regular ℚ 2).shift (-2) 1).carrier from
      ((1 : MvPolynomial (Fin 2) ℚ), (0 : MvPolynomial (Fin 2) ℚ)))
  let tgt : mulFirstCone.carrier :=
    (show (Soergel.regular ℚ 2).carrier × ((Soergel.regular ℚ 2).shift (-2) 1).carrier from
      ((0 : MvPolynomial (Fin 2) ℚ), (1 : MvPolynomial (Fin 2) ℚ)))
  let v : ↥(LinearMap.ker (mulFirstCone.koszulOn ∅)) :=
    ⟨fun _ => one, LinearMap.mem_ker.mpr (LinearMap.congr_fun hK _)⟩
  let c : mulFirstCone.HochschildTotal ∅ := Submodule.Quotient.mk v
  have hc : TwistedAction.basepointD mulFirstCone ∅ 0 (Submodule.Quotient.mk c) = 0 := by
    refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨Submodule.Quotient.mk
      ⟨fun _ => tgt, LinearMap.mem_ker.mpr (LinearMap.congr_fun hK _)⟩,
      congrArg Submodule.Quotient.mk (Subtype.ext (funext fun I => ?_))⟩
    refine Prod.ext ?_ ?_
    · exact map_zero ((Soergel.regular ℚ 2).xl 0)
    · exact ((congrArg (_ + ·) (map_zero ((Soergel.regular ℚ 2).shift (-2) 1).d)).trans
        (add_zero _)).symm
  refine ⟨Submodule.Quotient.mk ⟨Submodule.Quotient.mk c, hc⟩, ?_, ?_⟩
  · refine ⟨⟨Submodule.Quotient.mk c, hc⟩, ⟨c, ⟨v, (mem_koszulPiece _ _).mpr fun I => ?_, rfl⟩,
      rfl⟩, rfl⟩
    refine ⟨⟨?_, zero_mem _⟩, fun h => absurd ?_ h⟩
    · change (1 : MvPolynomial (Fin 2) ℚ) ∈
        (if (0 : ℤ) = 0 then polyPiece ℚ 2 (0 + 2 * 0) else ⊥)
      simpa using one_mem_polyPiece ℚ 2
    · have : I.1 = ∅ := Finset.subset_empty.mp I.2
      simp [this]
  · intro h
    obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).mp h
    obtain ⟨w₁, rfl⟩ := Submodule.mkQ_surjective _ w
    obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective _ w₁
    obtain ⟨y₁, hy⟩ := (Submodule.Quotient.eq _).mp hw
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y₁
    obtain ⟨ψ, hψ⟩ := (Submodule.Quotient.eq _).mp hy
    have h1 := congrArg Prod.fst
      (congrFun (hψ.symm.trans (LinearMap.congr_fun hK ψ)) ⟨∅, Finset.empty_subset _⟩)
    let p : MvPolynomial (Fin 2) ℚ := (y.1 ⟨∅, Finset.empty_subset _⟩).1
    change MvPolynomial.X 0 * p - ((0 : MvPolynomial (Fin 2) ℚ) - 1) = 0 at h1
    refine one_ne_X_mul (0 : Fin 2) (-p) ?_
    linear_combination h1

/-- On the exterior algebra in `a`, `b` with homotopies `-(a + b)`, `a`, `b` along a cycle of three
strands and `u 2 = a b`, the operator `F 2` takes the class of `1` to that of `2 a b`, one `a b`
coming from the cycle. -/
theorem threeCycle_basepointClass (hσ : ∀ i, (finRotate 3).SameCycle 0 i) (h1) (h2) :
    TwistedAction.threeCycle.basepointClass 0 (Finset.erase_subset (0 : Fin 3) Finset.univ) hσ 2
        le_rfl (Submodule.Quotient.mk
          ⟨Submodule.Quotient.mk (threeCycleClass ![1, 0, 0, 0]), h1⟩) =
      Submodule.Quotient.mk ⟨Submodule.Quotient.mk (threeCycleClass ![0, 0, 0, 2]), h2⟩ := by
  refine congrArg Submodule.Quotient.mk (Subtype.ext (congrArg Submodule.Quotient.mk ?_))
  change TwistedAction.threeCycle.hochschildClass Finset.univ 0 2 _ = _
  rw [TwistedAction.hochschildClass_eq_hochschildEnd]
  refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun I => ?_))
  change ((⟨TwistedAction.threeCycle.u 2, _⟩ + cycleCorrection (finRotate 3) _ _ 0 2 :
    threeCycleComplex.biCentralizer) : Module.End ℚ threeCycleComplex.carrier) _ = _
  rw [Subalgebra.coe_add, ← Subalgebra.coe_val, ← AlgHom.coe_toRingHom,
    IsTwistedAction.map_cycleCorrection]
  obtain ⟨hA, hB, hBA⟩ := threeCycle_products
  have hval : TwistedAction.threeCycle.u 2 +
      cycleCorrection (finRotate 3) (fun i => threeCycleComplex.xl i)
        TwistedAction.threeCycle.ξ 0 2 = threeCycleA * threeCycleB + threeCycleA * threeCycleB := by
    simp [cycleCorrection, hThree_two, Finset.sum_range_succ, Finset.sum_Ico_eq_sum_range,
      TwistedAction.threeCycle, threeCycleXi, pow_succ, add_mul, mul_add, hA, hB, hBA]
  refine (LinearMap.congr_fun hval _).trans (funext fun (j : Fin 4) => ?_)
  change (threeCycleA (threeCycleB ![1, 0, 0, 0]) : Fin 4 → ℚ) j +
    (threeCycleA (threeCycleB ![1, 0, 0, 0]) : Fin 4 → ℚ) j = ![0, 0, 0, 2] j
  rw [threeCycleB_apply, threeCycleA_apply]
  fin_cases j <;> simp [one_add_one_eq_two]

theorem basepointD_threeCycle :
    TwistedAction.basepointD threeCycleComplex Finset.univ 0 = 0 := by
  have hd : threeCycleComplex.hochschildDifferential Finset.univ = 0 := by
    rw [hochschildDifferential]
    convert map_zero (threeCycleComplex.hochschildEnd Finset.univ)
    exact Subtype.ext rfl
  refine Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)
  change Submodule.Quotient.mk (threeCycleComplex.hochschildDifferential Finset.univ v) = _
  rw [hd]
  rfl

/-- Only zero gives the zero class at the base point of the cycle of three. -/
theorem threeCycle_class_ne_zero (v : Fin 4 → ℚ) (hv : v ≠ 0) (h2) :
    (Submodule.Quotient.mk ⟨Submodule.Quotient.mk (threeCycleClass v), h2⟩ :
      threeCycleComplex.BasepointHomology Finset.univ 0) ≠ 0 := by
  intro h
  obtain ⟨t, ht⟩ := (Submodule.Quotient.mk_eq_zero _).mp h
  have h' := ht.symm.trans (LinearMap.congr_fun basepointD_threeCycle t)
  obtain ⟨s, hs⟩ := (Submodule.Quotient.mk_eq_zero _).mp h'
  have hx : TwistedAction.hochschildX threeCycleComplex Finset.univ 0 = 0 := by
    rw [TwistedAction.hochschildX, show (⟨threeCycleComplex.xl 0,
      TwistedAction.xl_mem_biCentralizer _ 0⟩ : threeCycleComplex.biCentralizer) = 0 from
        Subtype.ext rfl, map_zero]
  rw [hx, LinearMap.zero_apply] at hs
  exact hv (threeCycleClass_injective (hs.symm.trans (Submodule.Quotient.mk_zero _).symm))

/-- On the full twist `B → B → R` of two strands `u 2` takes `R` to the left-most `B` by twice the
product of the maps back, as in the example of the source. -/
theorem fullTwist_u_two (f g h : MvPolynomial (Fin 2) k) :
    (rouquierAction k 2 [(0, true), (0, true)]).u 2
        (tmul (positiveEH k 2 0) ((positiveEH k 2 0).tensor (Soergel.regular k 2)) (topTerm f)
          (tmul (positiveEH k 2 0) (Soergel.regular k 2) (topTerm g) (ofPoly h))) =
      (2 : k) • tmul (positiveEH k 2 0) ((positiveEH k 2 0).tensor (Soergel.regular k 2))
        (backTerm f) (tmul (positiveEH k 2 0) (Soergel.regular k 2) (backTerm g) (ofPoly h)) :=
  rouquierAction_u_two_fullTwist f g h

/-- The crossing formula for the homotopy that is corrected: `u 2` of a word pairs the homotopies
of its first crossing with those of the rest, carried along by the crossing, and recurs. -/
theorem crossing_u_two (a : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool))
    (m : (if a.2 then positiveEH k n a.1 else negativeEH k n a.1).carrier)
    (t : (rouquierEH k n w).carrier) :
    (rouquierAction k n (a :: w)).u 2 (tmul _ _ m t) =
      tmul _ _ m ((rouquierAction k n w).u 2 t) +
        ∑ i, tmul _ _ ((TwistedAction.letter k n a).ξ i
          ((if a.2 then positiveEH k n a.1 else negativeEH k n a.1).sign m))
          ((rouquierAction k n w).ξ (Braid.BraidGroup.adjSwap n a.1 i) t) :=
  TwistedAction.word_u_two_cons a w m t

end

end Soergel.ReducedHomologySanity
