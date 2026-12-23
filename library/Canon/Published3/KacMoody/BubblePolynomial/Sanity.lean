/-
Tests for the polynomials in the bubbles of a region.
-/
import Canon.KacMoody.Bubble.Sanity
import Canon.Published3.KacMoody.BubblePolynomial

/-!
# Tests for `Published3.KacMoody.evalBubbles`
-/

namespace Published3.KacMoody

universe u v w

open CategoryTheory Bicategory _root_.KacMoody PresentedBicategory

section General

variable {I : Type u} {X : Type v} [AddCommGroup X] (k : Type w) [CommRing k] (α : I → X)
  (h : I → X →+ ℤ) (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)
  [Fact (IsBubbleCompatible α h Q c)]

/-- In a region with `⟨h_i, λ⟩ ≥ 0` the generators of colour `i` are the clockwise bubbles of
positive degree. -/
theorem evalBubbles_X_of_nonneg (i : I) (lam : X) (hi : 0 ≤ h i lam) (a : ℕ+) :
    evalBubbles k α h Q c lam (MvPolynomial.X (i, a)) = (U.fakeBubbles k α h Q c i lam a).1 := by
  have ha := a.pos
  let := endIdCommRing (U.obj k α h Q c lam)
  exact (MvPolynomial.aeval_X _ _).trans ((if_pos hi).trans
    ((Bubble.U_fakeBubbles_of_nonneg h Q c i lam a).1 (by omega)).symm)

/-- In a region with `⟨h_i, λ⟩ < 0` the generators of colour `i` are the counterclockwise bubbles of
positive degree. -/
theorem evalBubbles_X_of_neg (i : I) (lam : X) (hi : h i lam < 0) (a : ℕ+) :
    evalBubbles k α h Q c lam (MvPolynomial.X (i, a)) = (U.fakeBubbles k α h Q c i lam a).2 := by
  have ha := a.pos
  let := endIdCommRing (U.obj k α h Q c lam)
  exact (MvPolynomial.aeval_X _ _).trans ((if_neg (not_le.2 hi)).trans
    ((Bubble.U_fakeBubbles_of_nonneg h Q c i lam a).2 (by omega)).symm)

/-- The homomorphism preserves degrees: the generator with the index `(i, a)` has degree
`2 d_i a`. -/
theorem evalBubbles_mem_deg (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
    (hQ0 : ∀ i, Q i i = 0)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j))) (lam : X) {p : MvPolynomial (I × ℕ+) k} {n : ℤ}
    (hp : p.IsWeightedHomogeneous (fun q => 2 * (C.d q.1 : ℤ) * q.2) n) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    evalBubbles k α h Q c lam p ∈ Grading.deg (𝟙 (U.obj k α h Q c lam)) (𝟙 _) n := by
  let := U.grading k α h Q c C hα hQ0 hQ
  let D (n : ℤ) : AddSubgroup (End (𝟙 (U.obj k α h Q c lam))) := Grading.deg _ _ n
  have hmul {m n : ℤ} {s t : End (𝟙 (U.obj k α h Q c lam))} (hs : s ∈ D m) (ht : t ∈ D n) :
      s * t ∈ D (m + n) := by
    rw [add_comm]
    exact Grading.comp_mem ht hs
  have hC (r : k) : evalBubbles k α h Q c lam (MvPolynomial.C r) ∈ D 0 := by
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    exact mk_mem_grading_deg _ _ _ (Submodule.smul_mem _ r one_mem_homogeneousPart)
  have hX (q : I × ℕ+) :
      evalBubbles k α h Q c lam (MvPolynomial.X q) ∈ D (2 * (C.d q.1 : ℤ) * q.2) := by
    have h1 := Bubble.U_fakeBubbles_mem_deg k α h Q c C hα hQ0 hQ q.1 lam q.2
    rcases le_or_gt 0 (h q.1 lam) with hi | hi
    · exact Set.mem_of_eq_of_mem (evalBubbles_X_of_nonneg k α h Q c q.1 lam hi q.2) h1.1
    · exact Set.mem_of_eq_of_mem (evalBubbles_X_of_neg k α h Q c q.1 lam hi q.2) h1.2
  have hm (m : I × ℕ+ →₀ ℕ) (r : k) : evalBubbles k α h Q c lam (MvPolynomial.monomial m r) ∈
      D (Finsupp.weight (fun q => 2 * (C.d q.1 : ℤ) * q.2) m) := by
    induction m using Finsupp.induction_linear generalizing r with
    | zero => simpa using hC r
    | add m m' hm hm' =>
      rw [← mul_one r, ← MvPolynomial.monomial_mul, map_mul, map_add]
      exact hmul (hm r) (hm' 1)
    | single q j =>
      induction j generalizing r with
      | zero => simpa using hC r
      | succ j ih =>
        rw [Finsupp.single_add, ← mul_one r, ← MvPolynomial.monomial_mul, map_mul, map_add]
        refine hmul (ih r) ?_
        rw [Finsupp.weight_single, one_smul]
        exact hX q
  rw [p.as_sum, map_sum]
  exact AddSubgroup.sum_mem (D n) fun m h1 =>
    hp (MvPolynomial.mem_support_iff.1 h1) ▸ hm m _

end General

section RankOne

variable (k : Type w) [CommRing k] (Q : Unit → Unit → MvPolynomial (Fin 2) k) (ξ : k)

/-- The values of the dotted bubbles in the two-dimensional representation of `sl₂` in which the dot
is `ξ`: the clockwise bubble with `m` dots in the region `1` has the value `ξ ^ m`, and so has the
counterclockwise bubble with `m` dots in the region `-1`. -/
theorem characterU_dottedBubbles (m : ℕ) :
    RankOne.characterU Q 1 ξ _ _
        ((U.dottedBubbles k RankOne.root RankOne.coroot Q (fun _ _ => 1) () 1).1.1 m) = ξ ^ m ∧
      RankOne.characterU Q 1 ξ _ _
        ((U.dottedBubbles k RankOne.root RankOne.coroot Q (fun _ _ => 1) () (-1)).1.2 m) =
          ξ ^ m := by
  rw [(Bubble.U_dottedBubbles_sl2_eq_bubble k Q 1 m).1,
    (Bubble.U_dottedBubbles_sl2_eq_bubble k Q (-1) m).2]
  constructor
  · refine (character_cell (RankOne.charHom_U Q 1 ξ)
      (f := 𝟙 (U.obj k RankOne.root RankOne.coroot Q (fun _ _ => 1) 1))
      (g := 𝟙 (U.obj k RankOne.root RankOne.coroot Q (fun _ _ => 1) 1)) (Or.inr rfl) (Or.inr rfl)
      (bubbleCW_mem_cells (k := k) (α := RankOne.root) (1 : ℤ) () m)).trans ?_
    simp [bubbleCW, U.obj, PresentedBicategory.as, PresentedBicategory.mk, gen, layerVal, Gen.dom,
      Gen.cod, Gen.lunit, Gen.counit, Gen.dot, Gen.extra, leftDom, leftCod, act, RankOne.root,
      RankOne.support, RankOne.val, RankOne.valLeft]
  · refine (character_cell (RankOne.charHom_U Q 1 ξ)
      (f := 𝟙 (U.obj k RankOne.root RankOne.coroot Q (fun _ _ => 1) (-1)))
      (g := 𝟙 (U.obj k RankOne.root RankOne.coroot Q (fun _ _ => 1) (-1))) (Or.inl rfl) (Or.inl rfl)
      (bubbleCCW_mem_cells (k := k) (α := RankOne.root) (-1 : ℤ) () m)).trans ?_
    simp [bubbleCCW, U.obj, PresentedBicategory.as, PresentedBicategory.mk, gen, layerVal, Gen.dom,
      Gen.cod, Gen.unit, Gen.lcounit, Gen.dot, Gen.extra, leftDom, leftCod, act, RankOne.root,
      RankOne.support, RankOne.val, RankOne.valLeft]

/-- In the two-dimensional representation of `sl₂` in which the dot is `ξ`, the generator of degree
`2 a` of the region `1` or `-1` is `ξ ^ a`, and a polynomial in these generators has its value
there. -/
theorem characterU_evalBubbles {lam : ℤ} (hlam : lam ∈ RankOne.support)
    (p : MvPolynomial (Unit × ℕ+) k) :
    RankOne.characterU Q 1 ξ _ _
        (evalBubbles k RankOne.root RankOne.coroot Q (fun _ _ => 1) lam p) =
      MvPolynomial.eval (fun q => ξ ^ (q.2 : ℕ)) p := by
  have h1 : RankOne.characterU Q 1 ξ _ _
      (𝟙 (𝟙 (U.obj k RankOne.root RankOne.coroot Q (fun _ _ => 1) lam))) = 1 :=
    character_id (RankOne.charHom_U Q 1 ξ) hlam
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul]
    simpa using congrArg (r • ·) h1
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p q hp =>
    obtain ⟨⟨⟩, a⟩ := q
    rw [map_mul, End.mul_def, RankOne.characterU_comp, hp, map_mul, mul_comm, MvPolynomial.eval_X]
    congr 1
    have ha := a.pos
    rcases hlam with rfl | rfl
    · rw [evalBubbles_X_of_neg k _ _ Q _ () (-1) (by decide),
        (Bubble.U_fakeBubbles_of_nonneg _ Q _ () (-1) a).2 (by simp [RankOne.coroot])]
      exact (characterU_dottedBubbles k Q ξ _).2.trans (by simp [RankOne.coroot])
    · rw [evalBubbles_X_of_nonneg k _ _ Q _ () 1 (by decide),
        (Bubble.U_fakeBubbles_of_nonneg _ Q _ () 1 a).1 (by simp [RankOne.coroot])]
      exact (characterU_dottedBubbles k Q ξ _).1.trans (by simp [RankOne.coroot])

end RankOne

end Published3.KacMoody
