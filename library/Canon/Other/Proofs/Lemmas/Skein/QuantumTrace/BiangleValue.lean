import Canon.Other.Proofs.Lemmas.DiagramAlgebra.MatchingWeight
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.WeightMap
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TangleStateSum.Beside
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TangleStateSum.Elementary
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TangleStateSum.PairingIso
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TangleStateSum.Stacked
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Biangle

/-!
# The value of a tangle code in the biangle

The crossings of a code are resolved with `A = ω⁻²`, each circle gives `-(A² + A⁻²)` and each
matching of the ends gives the product of the weights of its arcs: the bottom points are the ends
on the bottom edge by increasing height, the top points those on the top edge. With a power of the
curl factor `-A³` that makes up the difference between framing and writhe, this is kept by the
Reidemeister moves.
-/

noncomputable section

namespace Canon

open Finset LaurentPolynomial CategoryTheory

namespace UnorientedVirtualTangleDiagram

variable {b : ℕ} {R S : Type*} [CommRing R] [CommRing S] (D : UnorientedVirtualTangleDiagram b)

/-- A ring map carries the pairing sums to those at the images of the weights. -/
theorem map_pairingSum (φ : R →+* S) (u v d : R) (P : EndPairing b) :
    φ (D.pairingSum u v d P) = D.pairingSum (φ u) (φ v) (φ d) P := by
  simp only [pairingSum, map_sum]
  refine sum_congr rfl fun B _ => ?_
  split_ifs <;> simp

/-- The pairing sums are homogeneous of the number of crossings in the two weights. -/
theorem pairingSum_mul_left (a u v d : R) (P : EndPairing b) :
    D.pairingSum (a * u) (a * v) d P = a ^ D.numCrossings * D.pairingSum u v d P := by
  classical
  simp only [pairingSum, mul_sum, mul_ite, mul_zero, mul_pow]
  refine sum_congr rfl fun B _ => if_congr Iff.rfl ?_ rfl
  have hle : B.card ≤ D.numCrossings := by simpa using B.card_le_univ
  have hpow : a ^ D.numCrossings = a ^ (D.numCrossings - B.card) * a ^ B.card := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [hpow]
  ring

end UnorientedVirtualTangleDiagram

namespace QuantumTrace

open UnorientedVirtualTangleDiagram VirtualTangleDiagram

variable {n m : ℕ} {R : Type*} [CommRing R] (ω : Rˣ)

/-- The arcs at the two edges of the biangle straighten each other. -/
theorem isSnakePair_biangle : PlanarMatching.IsSnakePair (cupWeight ω) (capWeight ω) := by
  have h := ω.mul_inv
  constructor <;> intro x y <;>
    rcases Int.units_eq_one_or x with rfl | rfl <;> rcases Int.units_eq_one_or y with rfl | rfl <;>
    simp [cupWeight, capWeight] <;> grind

/-- A loop in the biangle has the value `-(A² + A⁻²)`. -/
theorem loopValue_biangle :
    PlanarMatching.loopValue (cupWeight ω) (capWeight ω) =
      -((ω : R) ^ 4 + ((ω⁻¹ : Rˣ) : R) ^ 4) := by
  rw [← sum_capWeight_mul_cupWeight ω, PlanarMatching.loopValue]
  simp only [mul_comm]

/-- The matrix of a code in the biangle, at the signs of the bottom and of the top ends: the sum
over the matchings of their pairing sums at `A = ω⁻²` times their weights. -/
def biangleMatrix (D : UnorientedVirtualTangleDiagram (n + m)) :
    Matrix (Fin n → ℤˣ) (Fin m → ℤˣ) R :=
  ∑ P : PlanarMatching n m,
    D.pairingSum (smoothingWeight ω true : R) (smoothingWeight ω false : R)
        (PlanarMatching.loopValue (cupWeight ω) (capWeight ω)) (toEndPairing P) •
      PlanarMatching.weightMatrix (cupWeight ω) (capWeight ω) P

/-- The entries of the matrix of a code in the biangle. -/
theorem biangleMatrix_apply (D : UnorientedVirtualTangleDiagram (n + m)) (s : Fin n → ℤˣ)
    (t : Fin m → ℤˣ) :
    biangleMatrix ω D s t = ∑ P : PlanarMatching n m,
      D.pairingSum (smoothingWeight ω true : R) (smoothingWeight ω false : R)
          (PlanarMatching.loopValue (cupWeight ω) (capWeight ω)) (toEndPairing P) *
        PlanarMatching.weightMatrix (cupWeight ω) (capWeight ω) P s t := by
  simp [biangleMatrix, Matrix.sum_apply]

/-- The signs at the bottom and at the top of a nonzero value have the same sum. -/
theorem biangleMatrix_eq_zero (D : UnorientedVirtualTangleDiagram (n + m)) {s : Fin n → ℤˣ}
    {t : Fin m → ℤˣ} (h : ∑ i, (s i : ℤ) ≠ ∑ j, (t j : ℤ)) : biangleMatrix ω D s t = 0 := by
  rw [biangleMatrix_apply]
  refine sum_eq_zero fun P _ => ?_
  rw [PlanarMatching.weightMatrix_eq_zero (fun a : ℤˣ => (a : ℤ))
    (fun a b hab => ?_) (fun a b hab => ?_) P h, mul_zero] <;>
    rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    simp [cupWeight, capWeight] at hab ⊢

/-- The matrix of a code is that of its state sum in the Temperley–Lieb category. -/
theorem biangleMatrix_eq_weightMap (D : UnorientedVirtualTangleDiagram (n + m)) :
    biangleMatrix ω D = TL.weightMap (cupWeight ω) (capWeight ω)
      (D.matchingSum (smoothingWeight ω true : R) (smoothingWeight ω false : R)
        (PlanarMatching.loopValue (cupWeight ω) (capWeight ω))) := by
  simp [biangleMatrix, matchingSum, map_sum]

/-- Isomorphic codes have the same matrix. -/
theorem biangleMatrix_eq_of_isIso {D D' : UnorientedVirtualTangleDiagram (n + m)}
    (h : D.IsIso D') : biangleMatrix ω D = biangleMatrix ω D' := by
  rw [biangleMatrix_eq_weightMap, biangleMatrix_eq_weightMap, h.matchingSum_eq]

/-- The matrix of a stack of codes is the product of the matrices, the lower code first. -/
theorem biangleMatrix_eq_mul {k : ℕ} {D : UnorientedVirtualTangleDiagram (n + m)}
    {E : UnorientedVirtualTangleDiagram (m + k)} {G : UnorientedVirtualTangleDiagram (n + k)}
    {e : Fin D.numCrossings ⊕ Fin E.numCrossings ≃ Fin G.numCrossings} (H : IsStack D E G e)
    (hD : D.IsPlanar) (hE : E.IsPlanar) (hG : G.IsPlanar) :
    biangleMatrix ω G = biangleMatrix ω D * biangleMatrix ω E := by
  simp only [biangleMatrix_eq_weightMap, H.matchingSum_eq hD hE hG,
    TL.weightMap_comp (isSnakePair_biangle ω)]

/-- The matrix of codes side by side is the Kronecker product of the matrices. -/
theorem biangleMatrix_append {n' m' : ℕ} {D : UnorientedVirtualTangleDiagram (n + m)}
    {E : UnorientedVirtualTangleDiagram (n' + m')}
    {G : UnorientedVirtualTangleDiagram ((n + n') + (m + m'))}
    {e : Fin D.numCrossings ⊕ Fin E.numCrossings ≃ Fin G.numCrossings} (H : IsBeside D E G e)
    (hD : D.IsPlanar) (hE : E.IsPlanar) (hG : G.IsPlanar) (s : Fin n → ℤˣ) (s' : Fin n' → ℤˣ)
    (t : Fin m → ℤˣ) (t' : Fin m' → ℤˣ) :
    biangleMatrix ω G (Fin.append s s') (Fin.append t t') =
      biangleMatrix ω D s t * biangleMatrix ω E s' t' := by
  simp only [biangleMatrix_eq_weightMap, H.matchingSum_eq hD hE hG, TL.weightMap_tensorHom]

/-- A matching drawn without crossings has the weights of its arcs. -/
theorem biangleMatrix_ofMatching (P : PlanarMatching n m) :
    biangleMatrix ω (ofMatching P) =
      PlanarMatching.weightMatrix (cupWeight ω) (capWeight ω) P := by
  rw [biangleMatrix_eq_weightMap, matchingSum_ofMatching, TL.weightMap_diagram]

/-- The matrix of a crossing at two neighbouring points: the combination of its smoothings. -/
def crossMatrix (o : Bool) (i : Fin (m + 1)) :
    Matrix (Fin (m + 2) → ℤˣ) (Fin (m + 2) → ℤˣ) R :=
  (smoothingWeight ω o : R) • 1 +
    ((smoothingWeight ω o)⁻¹ : Rˣ) •
      (PlanarMatching.weightMatrix (cupWeight ω) (capWeight ω) (PlanarMatching.capAt i) *
        PlanarMatching.weightMatrix (cupWeight ω) (capWeight ω) (PlanarMatching.cupAt i))

/-- The matrix of a single crossing, `o` telling whether the upper strand rises. -/
theorem biangleMatrix_singleCrossing (o : Bool) :
    biangleMatrix (n := 2) (m := 2) ω (singleCrossing o) = crossMatrix ω o (0 : Fin 1) := by
  have hv : ((smoothingWeight ω true)⁻¹ : Rˣ) = smoothingWeight ω false := by
    simp [smoothingWeight]
  have hcap : PlanarMatching.capAt (0 : Fin 1) = PlanarMatching.cap := by decide
  have hcup : PlanarMatching.cupAt (0 : Fin 1) = PlanarMatching.cup := by decide
  cases o <;> simp only [biangleMatrix_eq_weightMap, matchingSum_singleCrossing_true,
    matchingSum_singleCrossing_false, map_add, map_smul, ← TL.diagram_id, TL.weightMap_diagram,
    TL.weightMap_comp (isSnakePair_biangle ω), PlanarMatching.weightMatrix_id, crossMatrix, hcap,
    hcup, ← hv, inv_inv, Units.smul_def]

/-- The value `-A³` of a curl. -/
def curlFactor : Rˣ := -smoothingWeight ω true ^ 3

/-- The crossings of a code contribute the curl factor once for each negative one and its inverse
for each positive one. -/
theorem curlFactor_zpow_neg_writhe {b : ℕ} (D : VirtualTangleDiagram b) :
    ((curlFactor ω ^ (-∑ c, D.sign c) : Rˣ) : R) =
      ∏ c, ((curlFactor ω ^ (-D.sign c) : Rˣ) : R) := by
  rw [← Units.coe_prod, ← sum_neg_distrib]
  exact congrArg Units.val
    (map_sum (zpowersHom Rˣ (curlFactor ω)).toAdditiveRight (fun c => -D.sign c) univ)

/-- Codes equivalent by the moves have the same matrices after multiplication by the powers of the
curl factor, for integers whose sums with the writhes agree. -/
theorem smul_biangleMatrix_eq_of_moveEquiv {D D' : VirtualTangleDiagram (n + m)}
    (h : D.MoveEquiv D') {F F' : ℤ} (hF : F + ∑ c, D.sign c = F' + ∑ c, D'.sign c) :
    ((curlFactor ω ^ F : Rˣ) : R) • biangleMatrix ω D.toUnorientedVirtualTangleDiagram =
      ((curlFactor ω ^ F' : Rˣ) : R) • biangleMatrix ω D'.toUnorientedVirtualTangleDiagram := by
  let A : Rˣ := smoothingWeight ω true
  let φ : ℤ[T;T⁻¹] →+* R := eval₂ (Int.castRingHom R) (-A ^ 2)
  have hφT : ∀ k : ℤ, φ (T k) = (((-A ^ 2) ^ k : Rˣ) : R) := eval₂_T _ _
  have hv : (A : R) * φ (-T (-1)) = (smoothingWeight ω false : R) := by
    have h := ω.mul_inv
    simp [map_neg, hφT, A, smoothingWeight]
    grind
  have hd : φ (T 1 + T (-1)) = PlanarMatching.loopValue (cupWeight ω) (capWeight ω) := by
    have h := ω.mul_inv
    simp [map_add, hφT, A, smoothingWeight, loopValue_biangle]
    grind
  have hfac : ∀ p : Bool, φ (crossingFactor p) =
      ((curlFactor ω ^ (-if p then 1 else -1 : ℤ) : Rˣ) : R) * (A : R) := by
    have h := ω.mul_inv
    intro p
    cases p <;> simp [crossingFactor, map_neg, hφT, A, smoothingWeight, curlFactor] <;> grind
  have hpair : ∀ (E : VirtualTangleDiagram (n + m)) (P : PlanarMatching n m),
      φ ((∏ c, crossingFactor (E.isPositive c)) *
          E.toUnorientedVirtualTangleDiagram.pairingSum 1 (-T (-1)) (T 1 + T (-1))
            (toEndPairing P)) =
        ((curlFactor ω ^ (-∑ c, E.sign c) : Rˣ) : R) *
          E.toUnorientedVirtualTangleDiagram.pairingSum (smoothingWeight ω true : R)
            (smoothingWeight ω false : R)
            (PlanarMatching.loopValue (cupWeight ω) (capWeight ω)) (toEndPairing P) := fun E P => by
    rw [map_mul, map_prod, map_pairingSum, hd, map_one, ← hv, curlFactor_zpow_neg_writhe]
    have hl := E.toUnorientedVirtualTangleDiagram.pairingSum_mul_left (A : R) 1 (φ (-T (-1)))
      (PlanarMatching.loopValue (cupWeight ω) (capWeight ω)) (toEndPairing P)
    rw [mul_one] at hl
    rw [hl]
    simp only [hfac, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, sign, mul_assoc]
  rw [biangleMatrix, biangleMatrix, smul_sum, smul_sum]
  refine sum_congr rfl fun P _ => ?_
  rw [smul_smul, smul_smul]
  congr 1
  have he := congrArg φ (pairingSum_eq_of_closeUp h.prod_mul_smoothingSum_closeUp_eq
    (toEndPairing P))
  rw [hpair, hpair] at he
  have hsplit : ∀ G a : ℤ,
      ((curlFactor ω ^ G : Rˣ) : R) =
        ((curlFactor ω ^ (G + a) : Rˣ) : R) * ((curlFactor ω ^ (-a) : Rˣ) : R) := fun G a => by
    rw [← Units.val_mul, ← zpow_add, add_neg_cancel_right]
  rw [hsplit F (∑ c, D.sign c), hsplit F' (∑ c, D'.sign c), hF, mul_assoc, mul_assoc, he]

end QuantumTrace

end Canon
