/-
The symmetry of a block and the diagonal form of its octahedra.
-/
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.MoveIdentities
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.BlockRing
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.LoopBasic

/-!
# The symmetry of a block

The weight of a block does not depend on the names of its four corners, and each of its two
octahedra, coned from its centre, is the sum of four tetrahedra round a diagonal.

## Main results

* `TuraevViro.ShadowLink.blockWeight_comp_perm`
* `TuraevViro.ShadowLink.blockWeight_eq_ring`
-/

noncomputable section

open Finset
open Canon Canon.RobertsDouble

namespace TuraevViro.ShadowLink

variable {r : ℕ} {q : ℂˣ}

/-- Two corners of each strand. -/
private def strandCorners : Fin 6 → Fin 4 × Fin 4 :=
  ![(0, 1), (0, 2), (0, 3), (2, 3), (1, 3), (1, 2)]

/-- A strand is that between its two corners. -/
private theorem strandBetween_corners : ∀ m, (strandCorners m).1 ≠ (strandCorners m).2 ∧
    FundamentalShadowLink.strandBetween (strandCorners m).1 (strandCorners m).2 = m := by
  decide

/-- Two corners are those of the strand between them. -/
private theorem corners_strandBetween : ∀ a b : Fin 4, a ≠ b →
    strandCorners (FundamentalShadowLink.strandBetween a b) = (a, b) ∨
      strandCorners (FundamentalShadowLink.strandBetween a b) = (b, a) := by
  decide

/-- The strand between two corners does not depend on their order. -/
theorem strandBetween_comm : ∀ a b : Fin 4,
    FundamentalShadowLink.strandBetween a b = FundamentalShadowLink.strandBetween b a := by
  decide

/-- The strand of the images of the corners of a strand. -/
private def strandImage (π : Fin 4 → Fin 4) (m : Fin 6) : Fin 6 :=
  FundamentalShadowLink.strandBetween (π (strandCorners m).1) (π (strandCorners m).2)

/-- The image of the strand between two corners is the strand between their images. -/
private theorem strandImage_strandBetween (π : Fin 4 → Fin 4) {a b : Fin 4} (h : a ≠ b) :
    strandImage π (FundamentalShadowLink.strandBetween a b) =
      FundamentalShadowLink.strandBetween (π a) (π b) := by
  rcases corners_strandBetween a b h with e | e <;> rw [strandImage, e]
  exact strandBetween_comm _ _

/-- The images of the strands under a permutation of the corners. -/
private def strandPerm (π : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 6) where
  toFun := strandImage π
  invFun := strandImage π.symm
  left_inv m := by
    obtain ⟨hne, hm⟩ := strandBetween_corners m
    conv_lhs => enter [2]; rw [strandImage]
    rw [strandImage_strandBetween _ (π.injective.ne hne)]
    simpa using hm
  right_inv m := by
    obtain ⟨hne, hm⟩ := strandBetween_corners m
    conv_lhs => enter [2]; rw [strandImage]
    rw [strandImage_strandBetween _ (π.symm.injective.ne hne)]
    simpa using hm

/-- The two corners of an edge of an octahedron other than its own. -/
private theorem otherTwo_spec : ∀ i k : Fin 4, i ≠ k → (otherTwo i k).1 ≠ (otherTwo i k).2 ∧
    (otherTwo i k).1 ≠ i ∧ (otherTwo i k).1 ≠ k ∧
      (otherTwo i k).2 ≠ i ∧ (otherTwo i k).2 ≠ k := by
  decide

/-- The complementary pair of two corners is unique. -/
private theorem pair_unique {i k a b c d : Fin 4} (hik : i ≠ k) (hab : a ≠ b) (hai : a ≠ i)
    (hak : a ≠ k) (hbi : b ≠ i) (hbk : b ≠ k) (hcd : c ≠ d) (hci : c ≠ i) (hck : c ≠ k)
    (hdi : d ≠ i) (hdk : d ≠ k) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  omega

/-- A face with its three edges and the three spokes to its vertices, each edge named by the
vertex opposite to it. -/
private def faceTerm (q : ℂˣ) (y z : Fin 3 → Colour r) : ℂ :=
  tetrahedronTerm r q (y 2).1 (y 1).1 (y 0).1 (z 2).1 (z 1).1 (z 0).1

/-- The term of a face does not depend on the names of its vertices. -/
private theorem faceTerm_comp_perm (y z : Fin 3 → Colour r) (σ : Equiv.Perm (Fin 3)) :
    faceTerm q (fun n => y (σ n)) (fun n => z (σ n)) = faceTerm q y z := by
  have e₁ := σ.injective.ne (show (0 : Fin 3) ≠ 1 by decide)
  have e₂ := σ.injective.ne (show (0 : Fin 3) ≠ 2 by decide)
  have e₃ := σ.injective.ne (show (1 : Fin 3) ≠ 2 by decide)
  simp only [faceTerm]
  revert e₁ e₂ e₃
  generalize σ 0 = a, σ 1 = b, σ 2 = c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> intro e₁ e₂ e₃ <;>
    first
      | exact absurd rfl e₁
      | exact absurd rfl e₂
      | exact absurd rfl e₃
      | rfl
      | exact tetrahedronTerm_swap01 ..
      | exact tetrahedronTerm_swap12 ..
      | exact (tetrahedronTerm_swap01 ..).trans (tetrahedronTerm_swap12 ..)
      | exact (tetrahedronTerm_swap12 ..).trans (tetrahedronTerm_swap01 ..)
      | exact ((tetrahedronTerm_swap01 ..).trans (tetrahedronTerm_swap12 ..)).trans
          (tetrahedronTerm_swap01 ..)

/-- The triangle of an edge of an octahedron and the centre. -/
private def edgeTerm (q : ℂˣ) (x : Fin 4 → Fin 4 → Colour r) (s : Fin 6 → Colour r)
    (e : Fin 4 × Fin 4) : ℂ :=
  triangleInv r q (x e.1 e.2).1
    (s (FundamentalShadowLink.strandBetween e.1 (otherTwo e.1 e.2).1)).1
    (s (FundamentalShadowLink.strandBetween e.1 (otherTwo e.1 e.2).2)).1

/-- The tetrahedron on the triangle of a corner. -/
private def cornerTerm (q : ℂˣ) (x : Fin 4 → Fin 4 → Colour r) (s : Fin 6 → Colour r)
    (i : Fin 4) : ℂ :=
  faceTerm q (cornerColours x i) (cornerStrandColours s i)

/-- The tetrahedron on the triangle opposite to a corner. -/
private def hexagonTerm (q : ℂˣ) (x : Fin 4 → Fin 4 → Colour r) (s : Fin 6 → Colour r)
    (k : Fin 4) : ℂ :=
  faceTerm q (faceColours x k) fun n =>
    s (FundamentalShadowLink.strandBetween (k.succAbove (n + 1)) (k.succAbove (n + 2)))

/-- The sum of an octahedron in these terms. -/
private theorem cubeSum_eq_sum (x : Fin 4 → Fin 4 → Colour r) :
    cubeSum q x = (vertexFactor q r)⁻¹ * ∑ s : Fin 6 → Colour r,
      (∏ m, colorWeight q (s m).1) *
        (∏ e ∈ univ.filter fun e : Fin 4 × Fin 4 => e.1 ≠ e.2, edgeTerm q x s e) *
        (∏ i, cornerTerm q x s i) * ∏ k, hexagonTerm q x s k := by
  rw [cubeSum]
  refine congrArg _ (sum_congr rfl fun s _ => ?_)
  simp only [edgeTerm, cornerTerm, faceTerm, cornerColours, cornerStrandColours]
  refine congrArg _ (prod_congr rfl fun k _ => ?_)
  rw [hexagonTerm, ← faceTerm_comp_perm _ _ Fin.revPerm]
  have hk : ∀ k : Fin 4,
      FundamentalShadowLink.strandBetween (k.succAbove 1) (k.succAbove 2) =
        FundamentalShadowLink.strandBetween (k.succAbove (0 + 1)) (k.succAbove (0 + 2)) ∧
      FundamentalShadowLink.strandBetween (k.succAbove 0) (k.succAbove 2) =
        FundamentalShadowLink.strandBetween (k.succAbove (1 + 1)) (k.succAbove (1 + 2)) ∧
      FundamentalShadowLink.strandBetween (k.succAbove 0) (k.succAbove 1) =
        FundamentalShadowLink.strandBetween (k.succAbove (2 + 1)) (k.succAbove (2 + 2)) := by
    decide
  simp only [faceTerm, faceColours, Fin.revPerm_apply, show Fin.rev (2 : Fin 3) = 0 from rfl,
    show Fin.rev (1 : Fin 3) = 1 from rfl, show Fin.rev (0 : Fin 3) = 2 from rfl, (hk k).1,
    (hk k).2.1, (hk k).2.2]

/-- The places at a corner after a change of the names of the corners. -/
private theorem exists_succAbove_perm (π : Equiv.Perm (Fin 4)) (i : Fin 4) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ n, π (i.succAbove n) = (π i).succAbove (σ n) := by
  refine ⟨((finSuccAboveEquiv i).trans (π.subtypeEquiv fun a =>
    (π.injective.ne_iff (x := a) (y := i)).symm)).trans
    (finSuccAboveEquiv (π i)).symm, fun n => ?_⟩
  have h := (finSuccAboveEquiv (π i)).apply_symm_apply
    ((π.subtypeEquiv fun a =>
    (π.injective.ne_iff (x := a) (y := i)).symm) (finSuccAboveEquiv i n))
  exact (congrArg Subtype.val h).symm

/-- **The symmetry of a block.** -/
theorem blockWeight_comp_perm (x : Fin 4 → Fin 4 → Colour r) (π : Equiv.Perm (Fin 4)) :
    blockWeight q (fun a b => x (π a) (π b)) = blockWeight q x := by
  have hcube : cubeSum q (fun a b => x (π a) (π b)) = cubeSum q x := by
    rw [cubeSum_eq_sum, cubeSum_eq_sum]
    refine congrArg _ ?_
    rw [← (Equiv.arrowCongr (strandPerm π).symm (Equiv.refl (Colour r))).sum_comp]
    refine sum_congr rfl fun s _ => ?_
    have hs : ∀ a b : Fin 4, a ≠ b →
        s (strandPerm π (FundamentalShadowLink.strandBetween a b)) =
          s (FundamentalShadowLink.strandBetween (π a) (π b)) := fun a b h =>
      congrArg s (strandImage_strandBetween _ h)
    have happ : ∀ m, Equiv.arrowCongr (strandPerm π).symm (Equiv.refl (Colour r)) s m =
        s (strandPerm π m) := fun m => rfl
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_) ?_
    · exact Equiv.prod_comp (strandPerm π) fun m => colorWeight q (s m).1
    · refine prod_equiv (π.prodCongr π) (fun e => by simp [π.injective.eq_iff]) fun e he => ?_
      obtain ⟨a, b⟩ := e
      have hab : a ≠ b := by simpa using he
      obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := otherTwo_spec a b hab
      obtain ⟨g₁, g₂, g₃, g₄, g₅⟩ := otherTwo_spec (π a) (π b) (π.injective.ne hab)
      simp only [edgeTerm, happ, Equiv.prodCongr_apply, Prod.map_apply,
        hs _ _ h₂.symm, hs _ _ h₄.symm]
      rcases pair_unique (π.injective.ne hab) (π.injective.ne h₁) (π.injective.ne h₂)
        (π.injective.ne h₃) (π.injective.ne h₄) (π.injective.ne h₅) g₁ g₂ g₃ g₄ g₅ with
        ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rw [e₁, e₂]
      rw [triangleInv_rotate, triangleInv_swap, triangleInv_rotate, triangleInv_rotate]
    · refine Fintype.prod_equiv π _ _ fun i => ?_
      obtain ⟨σ, hσ⟩ := exists_succAbove_perm π i
      rw [cornerTerm, cornerTerm]
      refine Eq.trans ?_ (faceTerm_comp_perm _ _ σ)
      congr 1 <;> funext n
      · simp [cornerColours, hσ]
      · simp only [cornerStrandColours, happ, hs _ _ (i.succAbove_ne n).symm, hσ]
    · refine Fintype.prod_equiv π _ _ fun k => ?_
      obtain ⟨σ, hσ⟩ := exists_succAbove_perm π k
      rw [hexagonTerm, hexagonTerm]
      refine Eq.trans ?_ (faceTerm_comp_perm _ _ σ)
      congr 1 <;> funext n
      · simp [faceColours, hσ]
      · simp only [happ,
          hs _ _ (k.succAbove_right_injective.ne (show n + 1 ≠ n + 2 by omega)), hσ]
        have h12 : σ (n + 1) ≠ σ (n + 2) := σ.injective.ne (by omega)
        have h1 : σ (n + 1) ≠ σ n := σ.injective.ne (by omega)
        have h2 : σ (n + 2) ≠ σ n := σ.injective.ne (by omega)
        have e : (σ (n + 1) = σ n + 1 ∧ σ (n + 2) = σ n + 2) ∨
            (σ (n + 1) = σ n + 2 ∧ σ (n + 2) = σ n + 1) := by omega
        rcases e with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rw [e₁, e₂]
        rw [strandBetween_comm]
  rw [blockWeight, blockWeight, hcube]
  refine congrArg _ (Fintype.prod_equiv π _ _ fun k => ?_)
  obtain ⟨σ, hσ⟩ := exists_succAbove_perm π k
  simp only [triInv, faceColours, hσ]
  exact triangleInv_perm q (fun n => (x ((π k).succAbove n) (π k)).1) σ

/-- The sum round a diagonal of an octahedron, with the weights of the colours. -/
def colourRing (q : ℂˣ) (A B z : Fin 4 → Colour r) : ℂ :=
  IsMoveSystem.ringOctahedron (fun a => colorWeight q a.1)
    (fun a b c => triangleInv r q a.1 b.1 c.1)
    (fun a b c d e f => tetrahedronTerm r q a.1 b.1 c.1 d.1 e.1 f.1) A B z

/-- The six spokes of an octahedron as those to the ends of a diagonal and those to its equator. -/
private def spokeEquiv : Colour r × Colour r × (Fin 4 → Colour r) ≃ (Fin 6 → Colour r) where
  toFun p := ![p.1, p.2.2 0, p.2.2 1, p.2.1, p.2.2 2, p.2.2 3]
  invFun s := (s 0, s 3, ![s 1, s 2, s 4, s 5])
  left_inv p := by
    refine Prod.ext rfl (Prod.ext rfl (funext fun n => ?_))
    fin_cases n <;> rfl
  right_inv s := by funext k; fin_cases k <;> rfl

/-- **An octahedron round its diagonal** from the strand `01` to the strand `23`. -/
theorem cubeSum_eq_ring (H : HasMoveIdentities r q (vertexFactor q r))
    (hK : vertexFactor q r ≠ 0) (x : Fin 4 → Fin 4 → Colour r) :
    cubeSum q x = colourRing q ![x 0 3, x 0 2, x 1 2, x 1 3] ![x 2 1, x 3 1, x 3 0, x 2 0]
      ![x 0 1, x 3 2, x 1 0, x 2 3] := by
  rw [cubeSum_eq_sum, inv_mul_eq_iff_eq_mul₀ hK, colourRing, IsMoveSystem.ringOctahedron,
    ← spokeEquiv.sum_comp]
  simp only [mul_comm (∏ n, triangleInv r q _ _ _)]
  rw [H.edgeVertex, Fintype.sum_prod_type]
  refine sum_congr rfl fun P _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun Q _ => sum_congr rfl fun y _ => ?_
  have hO : ∀ i k : Fin 4, otherTwo i k =
      ![![(1, 3), (2, 3), (1, 3), (1, 2)], ![(2, 3), (0, 3), (0, 3), (0, 2)],
        ![(1, 3), (0, 3), (0, 3), (0, 1)], ![(1, 2), (0, 2), (0, 1), (0, 2)]] i k := by
    decide
  have hS : ∀ (i : Fin 4) (n : Fin 3),
      i.succAbove n = ![![1, 2, 3], ![0, 2, 3], ![0, 1, 3], ![0, 1, 2]] i n := by
    decide
  rw [prod_filter, Fintype.prod_prod_type]
  simp only [Fin.prod_univ_four, Fin.prod_univ_six, edgeTerm, cornerTerm, hexagonTerm, faceTerm,
    cornerColours, faceColours, cornerStrandColours, spokeEquiv, Equiv.coe_fn_mk, hO,
    FundamentalShadowLink.strandBetween, hS, Fin.reduceAdd, Fin.reduceEq,
    ne_eq, not_true_eq_false, not_false_eq_true, if_true, if_false, one_mul, mul_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have c₀ : ∀ a b c d e f, tetrahedronTerm r q a b c d e f = tetrahedronTerm r q f a e c d b :=
    fun _ _ _ _ _ _ => (tetrahedronTerm_swap23 ..).trans (tetrahedronTerm_swap12 ..)
  have c₁ : ∀ a b c d e f, tetrahedronTerm r q a b c d e f = tetrahedronTerm r q f b d c e a :=
    fun _ _ _ _ _ _ => (tetrahedronTerm_swap12 ..).trans
      ((tetrahedronTerm_swap23 ..).trans (tetrahedronTerm_swap12 ..))
  have c₂ : ∀ a b c d e f, tetrahedronTerm r q a b c d e f = tetrahedronTerm r q d b f a e c :=
    fun _ _ _ _ _ _ => (tetrahedronTerm_swap12 ..).trans ((tetrahedronTerm_swap01 ..).trans
      ((tetrahedronTerm_swap23 ..).trans (tetrahedronTerm_swap12 ..)))
  have c₃ : ∀ a b c d e f, tetrahedronTerm r q a b c d e f = tetrahedronTerm r q d c e a f b :=
    fun _ _ _ _ _ _ => (tetrahedronTerm_swap01 ..).trans ((tetrahedronTerm_swap12 ..).trans
      ((tetrahedronTerm_swap01 ..).trans
        ((tetrahedronTerm_swap23 ..).trans (tetrahedronTerm_swap12 ..))))
  have hh : ∀ a b c, triangleInv r q a b c = triangleInv r q b c a := fun _ _ _ =>
    triangleInv_rotate ..
  rw [c₀ (x 0 3).1 (x 0 2).1, c₀ (x 3 0).1, c₁ (x 1 3).1, c₁ (x 3 1).1,
    c₂ (x 2 3).1 (x 1 3).1, c₂ (x 3 2).1 (x 3 1).1, c₃ (x 3 2).1 (x 1 2).1,
    c₃ (x 2 3).1 (x 2 1).1]
  simp only [Nat.reduceAdd, Fin.prod_univ_four, Fin.reduceAdd, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, hh (x _ _).1]
  rw [triangleInv_swap (y 3).1 (y 2).1, triangleInv_swap (y 3).1 Q.1,
    triangleInv_swap (y 0).1 Q.1, triangleInv_swap (y 0).1 (y 3).1,
    triangleInv_swap (y 2).1 Q.1, triangleInv_swap (y 1).1 Q.1]
  ring

/-- The weight of a block from one diagonal of its octahedra. -/
theorem blockWeight_eq_ring (H : HasMoveIdentities r q (vertexFactor q r))
    (hK : vertexFactor q r ≠ 0) (x : Fin 4 → Fin 4 → Colour r) :
    blockWeight q x = colourRing q ![x 0 3, x 0 2, x 1 2, x 1 3] ![x 2 1, x 3 1, x 3 0, x 2 0]
        ![x 0 1, x 3 2, x 1 0, x 2 3] ^ 2 *
      (triangleInv r q (x 1 0).1 (x 2 0).1 (x 3 0).1 *
        triangleInv r q (x 0 1).1 (x 2 1).1 (x 3 1).1 *
        triangleInv r q (x 0 2).1 (x 1 2).1 (x 3 2).1 *
        triangleInv r q (x 0 3).1 (x 1 3).1 (x 2 3).1) := by
  rw [blockWeight, cubeSum_eq_ring H hK]
  have hS : ∀ (i : Fin 4) (n : Fin 3),
      i.succAbove n = ![![1, 2, 3], ![0, 2, 3], ![0, 1, 3], ![0, 1, 2]] i n := by
    decide
  simp only [Fin.prod_univ_four, triInv, faceColours, hS, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]

end TuraevViro.ShadowLink

end
