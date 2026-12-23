/-
Tests for the standard flag triangle and the crossing element.
-/
import Canon.Lemmas.Links2.FlagTriangle.Gluing
import Canon.Published2.FlagTriangle

/-!
# Tests for `Published2.FlagTriangle`

* The standard triple is generic, and its vertex functions are the given coordinates.
* The crossing element exchanges the flags at the ends of the edge, and the edge functions of the
  four flags of two glued triangles are the given coordinates.
* Crossing an edge back and forth is the identity.
* In the plane the standard triple consists of three lines, and the crossing element is the matrix
  of the source for the cross-ratio.
-/

namespace Published2.FlagTriangle.Sanity

open FockGoncharov HigherTeichmuller Matrix
open scoped MatrixGroups

variable {K : Type} [Field K] {n : ℕ}

/-- The standard triple is in generic position. -/
theorem isGenericTriple (X : ℕ → ℕ → ℕ → Kˣ) :
    IsGenericTriple fun i => (standardFrames (n := n) X i : Flag K (n + 1)) :=
  isGenericTriple_snake _

/-- The vertex functions of the standard triple are the given coordinates. -/
theorem vertexCoordinate_eq (X : ℕ → ℕ → ℕ → Kˣ) {a b c : ℕ} (h : a + b + c + 2 = n) :
    vertexCoordinate (fun i => (standardFrames (n := n) X i : Flag K (n + 1)))
      ![a + 1, b + 1, c + 1] = X a b c :=
  vertexCoordinate_snake (fun a b c => X a c b) h

/-- The edge functions of two glued standard triples are the given coordinates. -/
theorem edgeCoordinate_eq (X X' : ℕ → ℕ → ℕ → Kˣ) (x : Fin n → Kˣ) (a : Fin n) :
    edgeCoordinate ![(standardFrames (n := n) X 0 : Flag K (n + 1)),
      crossingElement x • (standardFrames (n := n) X' 2 : Flag K (n + 1)),
      (standardFrames (n := n) X 1 : Flag K (n + 1)),
      (standardFrames (n := n) X 2 : Flag K (n + 1))] (a + 1) = x a :=
  edgeCoordinate_crossingElement X X' x a

private theorem edgeDiagonal_unitVec (x : Fin n → Kˣ) (k : Fin (n + 1)) :
    (edgeDiagonal x : GL (Fin (n + 1)) K).1 *ᵥ unitVec K n k =
      (∏ a ∈ Finset.univ.filter fun a : Fin n => k ≤ a.castSucc, (x a : K)) • unitVec K n k := by
  ext j
  rw [edgeDiagonal_mulVec, Pi.smul_apply, smul_eq_mul]
  by_cases h : j = k
  · rw [h]
  · simp [unitVec, Fin.val_ne_of_ne h]

private theorem apply_eq (g : GL (Fin (n + 1)) K) (c : Fin (n + 1) → K)
    (h : ∀ k : Fin (n + 1), g.1 *ᵥ unitVec K n k = c k • unitVec K n k) :
    g.1 = Matrix.diagonal c := by
  ext i j
  have h1 := congrFun ((colVec_eq g.1 j).trans (h j)) i
  rw [colVec, dif_pos j.2] at h1
  rw [show g.1 i j = _ from h1]
  by_cases hij : i = j
  · simp [hij, unitVec]
  · simp [hij, unitVec, Fin.val_ne_of_ne hij]

private theorem mem_borelUpper (g : GL (Fin (n + 1)) K) (c : Fin (n + 1) → K)
    (h : ∀ k : Fin (n + 1), g.1 *ᵥ unitVec K n k = c k • unitVec K n k) :
    g ∈ borelUpper (n + 1) K := by
  change Matrix.IsUpperTriangular g.1
  rw [apply_eq g c h]
  exact Matrix.blockTriangular_diagonal _

private theorem sign_unitVec (k : Fin (n + 1)) :
    (antidiagonalSign : GL (Fin (n + 1)) K).1 *ᵥ unitVec K n k =
      (-1 : K) ^ (k : ℕ) • unitVec K n (k.rev : ℕ) := by
  rw [antidiagonalSign_mulVec (by omega), Fin.val_rev, Nat.add_sub_add_right]

/-- The crossing element carries the flag at one end of the edge to the flag at the other end. -/
theorem crossingElement_smul (X X' : ℕ → ℕ → ℕ → Kˣ) (x : Fin n → Kˣ) :
    crossingElement x • (standardFrames (n := n) X' 0 : Flag K (n + 1)) =
        (standardFrames (n := n) X 1 : Flag K (n + 1)) ∧
      crossingElement x • (standardFrames (n := n) X' 1 : Flag K (n + 1)) =
        (standardFrames (n := n) X 0 : Flag K (n + 1)) := by
  set d : Fin (n + 1) → K := fun k =>
    ∏ a ∈ Finset.univ.filter fun a : Fin n => k ≤ a.castSucc, (x a : K)
  constructor
  · refine (mk_smul_flag _ _).trans (QuotientGroup.eq.2 (inv_mem_iff.1
      (mem_borelUpper _ (fun k => d k.rev) fun k => ?_)))
    have h : (edgeDiagonal x * antidiagonalSign * standardFrames X' 0)⁻¹ * standardFrames X 1 =
        (antidiagonalSign⁻¹ * (edgeDiagonal x * antidiagonalSign))⁻¹ := by
      simp [standardFrames]
    rw [h, inv_inv, Units.val_mul, Units.val_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      sign_unitVec, Matrix.mulVec_smul, edgeDiagonal_unitVec, smul_comm, Matrix.mulVec_smul,
      ← sign_unitVec, Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.one_mulVec]
  · refine (mk_smul_flag _ _).trans (QuotientGroup.eq.2 (inv_mem_iff.1
      (mem_borelUpper _ (fun k => (-1) ^ n * d k) fun k => ?_)))
    have h : (edgeDiagonal x * antidiagonalSign * standardFrames X' 1)⁻¹ * standardFrames X 0 =
        (edgeDiagonal x * (antidiagonalSign * antidiagonalSign))⁻¹ := by
      simp [standardFrames, mul_assoc]
    rw [h, inv_inv, Units.val_mul, Units.val_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      sign_unitVec, Matrix.mulVec_smul, sign_unitVec, Fin.rev_rev, smul_smul, ← pow_add,
      Matrix.mulVec_smul, edgeDiagonal_unitVec, smul_smul, Fin.val_rev]
    congr 3
    omega

/-- Crossing an edge back and forth is the identity. -/
theorem crossingElement_mul_rev (x : Fin n → Kˣ) :
    crossingElement x * crossingElement (fun a => x a.rev) =
      (1 : ProjGenLinGroup (Fin (n + 1)) K) := by
  have hd : ∀ k : Fin (n + 1), ∏ a ∈ Finset.univ.filter fun a : Fin n => k.rev ≤ a.castSucc,
      (x a.rev : K) = ∏ a ∈ Finset.univ.filter fun a : Fin n => ¬ k ≤ a.castSucc, (x a : K) :=
    fun k => Finset.prod_nbij' Fin.rev Fin.rev
      (by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.val_rev,
        Fin.val_castSucc]; omega)
      (by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.val_rev,
        Fin.val_castSucc]; omega)
      (fun a _ => Fin.rev_rev a) (fun a _ => Fin.rev_rev a) fun a _ => rfl
  have h : edgeDiagonal x * antidiagonalSign *
      (edgeDiagonal (fun a => x a.rev) * antidiagonalSign) =
        GeneralLinearGroup.scalar (Fin (n + 1)) ((-1) ^ n * ∏ a, x a) := by
    refine Units.ext ((apply_eq _ (fun _ => (-1) ^ n * ∏ a, (x a : K)) fun k => ?_).trans ?_)
    · have hk : (-1 : K) ^ (k : ℕ) * (-1) ^ (k.rev : ℕ) = (-1) ^ n := by
        rw [← pow_add, Fin.val_rev]
        congr 1
        omega
      simp only [mul_assoc, Units.val_mul, ← Matrix.mulVec_mulVec, sign_unitVec,
        edgeDiagonal_unitVec, Matrix.mulVec_smul, Fin.rev_rev, smul_smul, hd]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ fun a : Fin n => k ≤ a.castSucc,
        ← hk]
      congr 1
      ring
    · exact congrArg (fun t : K => Matrix.diagonal fun _ : Fin (n + 1) => t)
        (show (-1) ^ n * ∏ a, (x a : K) = (((-1) ^ n * ∏ a, x a : Kˣ) : K) by simp)
  rw [crossingElement, crossingElement, ← map_mul, h, ProjGenLinGroup.mk_scalar]

/-! ### The plane -/

private theorem sign_two : (antidiagonalSign : GL (Fin 2) K).1 = !![0, -1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [antidiagonalSign]

/-- In the plane the three flags are the lines spanned by `(1, 0)`, `(0, 1)` and `(-1, 1)`. -/
theorem standardFrames_two (X : ℕ → ℕ → ℕ → Kˣ) :
    (fun i => (standardFrames (n := 1) X i).1) =
      ![!![1, 0; 0, 1], !![0, -1; 1, 0], !![-1, -1; 1, 0]] := by
  have hN : (snakeTransition fun a b c => X a c b : GL (Fin 2) K).1 = !![1, 0; 1, 1] := by
    have h : (snakeTransition fun a b c => X a c b : GL (Fin 2) K) =
        rootEmbedding 0 (SpecialLinearGroup.lowerUnipotent 1) := by
      simp [snakeTransition]
    rw [h, coe_rootEmbedding]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [transvection]
  funext i
  fin_cases i
  · exact Matrix.one_fin_two
  · exact sign_two
  · change (antidiagonalSign : GL (Fin 2) K).1 * (snakeTransition _ : GL (Fin 2) K).1 = _
    rw [sign_two, hN]
    simp

/-- In the plane the crossing element is the matrix of page 183 of the source. -/
theorem crossingElement_two (x : Kˣ) (g : GL (Fin 2) K) (hg : g.1 = !![0, -(x : K); 1, 0]) :
    crossingElement (fun _ : Fin 1 => x) = ProjGenLinGroup.mk g := by
  have hD : (edgeDiagonal (fun _ : Fin 1 => x) : GL (Fin 2) K).1 = !![(x : K), 0; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [edgeDiagonal, Finset.filter_singleton]
  refine congrArg ProjGenLinGroup.mk (Units.ext ?_)
  change (edgeDiagonal (fun _ : Fin 1 => x) : GL (Fin 2) K).1 * antidiagonalSign.1 = g.1
  rw [hg, hD, sign_two]
  simp

end Published2.FlagTriangle.Sanity
