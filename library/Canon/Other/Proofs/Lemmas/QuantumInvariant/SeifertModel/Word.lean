import Canon.Other.Proofs.Lemmas.Braid.SeifertModel
import Canon.Other.Proofs.Lemmas.KnotPolynomial.CableFormula.Satellite
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BraidLine.Blocks

/-!
# Letters of the model braid of a Seifert manifold

The model braid is a product of pieces, each a conjugate of a word among the first strand and a
run of strands by the descending word that brings the first strand next to the run. The letters
are listed in the order in which they act, so the braid is their product from the end.

## Main definitions

* `Canon.BraidGroup.letterProd`: the product of numbered letters.
* `Canon.BraidLine.insertLetters`: letters on a run of strands with the first strand before it.
* `Canon.BraidLine.seifertPieces`, `Canon.BraidLine.piecesWord`: the pieces and their word.

## Main results

* `Canon.BraidGroup.letterProd_piecesWord_seifertPieces`
-/

noncomputable section

namespace Canon

namespace BraidGroup

/-- The product of numbered letters, those out of range counting as one. -/
def letterProd (n : ℕ) (v : List (ℕ × Bool)) : BraidGroup n :=
  (v.map fun a => cond a.2 (natGen n a.1) (natGen n a.1)⁻¹).prod

variable {n : ℕ}

@[simp] theorem letterProd_nil : letterProd n [] = 1 := rfl

@[simp] theorem letterProd_cons (a : ℕ × Bool) (v : List (ℕ × Bool)) :
    letterProd n (a :: v) = cond a.2 (natGen n a.1) (natGen n a.1)⁻¹ * letterProd n v :=
  List.prod_cons

@[simp] theorem letterProd_append (u v : List (ℕ × Bool)) :
    letterProd n (u ++ v) = letterProd n u * letterProd n v := by
  simp [letterProd]

/-- The word of numbered letters stands for their product. -/
theorem ofWord_toWord : ∀ v : List (ℕ × Bool),
    ofWord (CableFormula.toWord n v) = letterProd n v
  | [] => rfl
  | a :: v => by
    have ih := ofWord_toWord v
    unfold CableFormula.toWord at ih ⊢
    rw [List.filterMap_cons, letterProd_cons]
    by_cases h : a.1 < n - 1
    · simp [h, natGen_of_lt h, ih]
    · simp [h, ih, natGen]

end BraidGroup

namespace BraidLine

/-- The letters that carry the first strand over `o` strands to their right. -/
def upLetters (o : ℕ) : List (ℕ × Bool) :=
  (List.range o).map (·, true)

/-- The letters that carry it back. -/
def backLetters : ℕ → List (ℕ × Bool)
  | 0 => []
  | o + 1 => (o, false) :: backLetters o

/-- Letters on the first strand and the strands after the first `o + 1`, through the strand
carried over the `o` between. -/
def insertLetters (o : ℕ) (q : List (ℕ × Bool)) : List (ℕ × Bool) :=
  upLetters o ++ shift o q ++ backLetters o

/-- The letters of the clasps of a chain of `l` strands after the first. -/
def chainLetters : ℕ → List (ℕ × Bool)
  | 0 => []
  | l + 1 => (l, true) :: (l, true) :: chainLetters l

/-- The letters of a handle on three strands. -/
def handleLetters : List (ℕ × Bool) :=
  [(1, false), (0, false), (0, false), (0, false), (1, false), (1, false), (0, true), (0, true),
    (1, true), (1, true), (0, true), (1, true)]

/-- The pieces of the model: framings and letters. -/
def seifertPieces (cs : List (List ℤ)) (h : ℕ) : List (List ℤ × List (ℕ × Bool)) :=
  cs.map (fun c => (c, chainLetters c.length)) ++ List.replicate h ([0, 0], handleLetters)

/-- The letters of pieces placed one after another from the position after `o`, the last piece
acting first. -/
def piecesWord : ℕ → List (List ℤ × List (ℕ × Bool)) → List (ℕ × Bool)
  | _, [] => []
  | o, p :: ps => piecesWord (o + p.1.length) ps ++ insertLetters o p.2

theorem piecesWord_append : ∀ (o : ℕ) (ps ps' : List (List ℤ × List (ℕ × Bool))),
    piecesWord o (ps ++ ps') = piecesWord (o + (ps.flatMap (·.1)).length) ps' ++ piecesWord o ps
  | o, [], ps' => by simp [piecesWord]
  | o, p :: ps, ps' => by
    rw [List.cons_append, piecesWord, piecesWord_append, piecesWord, List.append_assoc,
      List.flatMap_cons, List.length_append, Nat.add_assoc]

theorem mem_upLetters {o : ℕ} {y : ℕ × Bool} (hy : y ∈ upLetters o) : y.1 < o := by
  simp only [upLetters, List.mem_map, List.mem_range] at hy
  obtain ⟨i, hi, rfl⟩ := hy
  exact hi

theorem mem_backLetters : ∀ {o : ℕ} {y : ℕ × Bool}, y ∈ backLetters o → y.1 < o
  | o + 1, y, hy => by
    rcases List.mem_cons.1 hy with rfl | hy
    · exact Nat.lt_succ_self o
    · exact (mem_backLetters hy).trans (Nat.lt_succ_self o)

theorem mem_chainLetters : ∀ {l : ℕ} {y : ℕ × Bool}, y ∈ chainLetters l → y.1 < l
  | l + 1, y, hy => by
    simp only [chainLetters, List.mem_cons] at hy
    rcases hy with rfl | rfl | hy
    · exact Nat.lt_succ_self l
    · exact Nat.lt_succ_self l
    · exact (mem_chainLetters hy).trans (Nat.lt_succ_self l)

theorem mem_handleLetters {y : ℕ × Bool} (hy : y ∈ handleLetters) : y.1 < 2 := by
  simp only [handleLetters, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem mem_seifertPieces {cs : List (List ℤ)} {h : ℕ} {p : List ℤ × List (ℕ × Bool)}
    (hp : p ∈ seifertPieces cs h) : ∀ y ∈ p.2, y.1 < p.1.length := by
  simp only [seifertPieces, List.mem_append, List.mem_map, List.mem_replicate] at hp
  rcases hp with ⟨c, -, rfl⟩ | ⟨-, rfl⟩
  · exact fun y hy => mem_chainLetters hy
  · exact fun y hy => mem_handleLetters hy

theorem mem_piecesWord : ∀ {o : ℕ} {ps : List (List ℤ × List (ℕ × Bool))},
    (∀ p ∈ ps, ∀ y ∈ p.2, y.1 < p.1.length) →
    ∀ {y : ℕ × Bool}, y ∈ piecesWord o ps → y.1 < o + (ps.flatMap (·.1)).length
  | o, [], _, y, hy => by simp [piecesWord] at hy
  | o, p :: ps, hps, y, hy => by
    rw [List.flatMap_cons, List.length_append]
    simp only [piecesWord, insertLetters, List.mem_append, List.mem_map] at hy
    rcases hy with hy | (hy | ⟨z, hz, rfl⟩) | hy
    · have := mem_piecesWord (fun r hr => hps r (List.mem_cons_of_mem _ hr)) hy
      omega
    · have := mem_upLetters hy
      omega
    · have := hps p (by simp) z hz
      simp only [Prod.map_fst]
      omega
    · have := mem_backLetters hy
      omega

end BraidLine

namespace BraidGroup

open BraidLine

variable {n : ℕ}

theorem letterProd_upLetters_reverse (o : ℕ) :
    letterProd n (upLetters o).reverse = (letterProd n (backLetters o).reverse)⁻¹ := by
  induction o with
  | zero => simp [upLetters, backLetters]
  | succ o ih =>
    simp only [upLetters, List.range_succ, List.map_append, List.reverse_append] at ih ⊢
    simp [backLetters, ih]

/-- The band from the first strand is the conjugate of a generator by the descending word. -/
theorem natBand_zero_eq_conj : ∀ {o : ℕ}, o + 1 < n →
    natBand n 0 (o + 1) = letterProd n (backLetters o).reverse * natGen n o *
      (letterProd n (backLetters o).reverse)⁻¹
  | 0, _ => by simp [backLetters]
  | o + 1, h => by
    rw [natBand_succ (Nat.succ_pos o), natBand_zero_eq_conj (o := o) (by omega)]
    set g := letterProd n (backLetters o).reverse
    have hg : Commute (natGen n (o + 1)) g := by
      refine Commute.list_prod_right _ _ fun x hx => ?_
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      have hc := commute_natGen (n := n) (i := o + 1) (j := a.1)
        (Or.inr (by have := mem_backLetters (List.mem_reverse.1 ha); omega))
      cases a.2
      · exact hc.inv_right
      · exact hc
    have key : natGen n (o + 1) * natGen n o * (natGen n (o + 1))⁻¹ =
        (natGen n o)⁻¹ * natGen n (o + 1) * natGen n o := by
      rw [mul_inv_eq_iff_eq_mul]
      simp only [mul_assoc]
      rw [eq_inv_mul_iff_mul_eq]
      simpa [mul_assoc] using natGen_braid (n := n) (i := o) (by omega)
    calc natGen n (o + 1) * (g * natGen n o * g⁻¹) * (natGen n (o + 1))⁻¹
        = g * (natGen n (o + 1) * natGen n o * (natGen n (o + 1))⁻¹) * g⁻¹ := by
          rw [← mul_assoc, ← mul_assoc, hg.eq]
          simp only [mul_assoc, hg.inv_inv.symm.eq]
      _ = _ := by
          rw [key]
          simp [backLetters, g, mul_assoc]

theorem letterProd_insertLetters (o : ℕ) (q : List (ℕ × Bool)) :
    letterProd n (insertLetters o q).reverse =
      letterProd n (backLetters o).reverse * letterProd n (BraidLine.shift o q).reverse *
        (letterProd n (backLetters o).reverse)⁻¹ := by
  simp [insertLetters, letterProd_upLetters_reverse, mul_assoc]

/-- The clasps of a chain as one piece. -/
theorem letterProd_insertLetters_chainLetters {o l : ℕ} (h : o + l < n) :
    letterProd n (insertLetters o (chainLetters l)).reverse = chainBraid n o l := by
  induction l with
  | zero => simp [letterProd_insertLetters, chainLetters, chainBraid]
  | succ l ih =>
    rw [letterProd_insertLetters] at ih ⊢
    simp only [chainBraid, List.range_succ, List.map_append, List.prod_append] at ih ⊢
    rw [← ih (by omega)]
    set g := letterProd n (backLetters o).reverse
    simp only [chainLetters, BraidLine.shift, List.map_cons, List.reverse_cons, Prod.map_apply,
      id_eq,
      letterProd_append, letterProd_cons, letterProd_nil, cond_true, mul_one, List.map_nil,
      List.prod_cons, List.prod_nil]
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · rw [if_pos rfl, Nat.add_zero, natBand_zero_eq_conj (by omega), pow_two]
      simp [chainLetters, g, mul_assoc]
    · rw [if_neg hl.ne', natBand_succ_self, pow_two]
      have hg : Commute g⁻¹ (natGen n (o + l)) := by
        refine (Commute.list_prod_left _ _ fun x hx => ?_).inv_left
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
        have hc := commute_natGen (n := n) (i := a.1) (j := o + l)
          (Or.inl (by have := mem_backLetters (List.mem_reverse.1 ha); omega))
        cases a.2
        · exact hc.inv_left
        · exact hc
      simp only [mul_assoc]
      rw [← mul_assoc g⁻¹, hg.eq, mul_assoc, hg.eq]

/-- The commutator of a handle as one piece. -/
theorem letterProd_insertLetters_handleLetters {o : ℕ} (h : o + 2 < n) :
    letterProd n (insertLetters o handleLetters).reverse =
      natBand n 0 (o + 1) ^ 2 * natBand n 0 (o + 2) ^ 2 *
        (natBand n 0 (o + 1) ^ 2)⁻¹ * (natBand n 0 (o + 2) ^ 2)⁻¹ := by
  rw [letterProd_insertLetters, natBand_succ (t := o + 1) (Nat.succ_pos o),
    natBand_zero_eq_conj (by omega)]
  set g := letterProd n (backLetters o).reverse
  have hg : Commute g (natGen n (o + 1)) := by
    refine Commute.list_prod_left _ _ fun x hx => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    have hc := commute_natGen (n := n) (i := a.1) (j := o + 1)
      (Or.inl (by have := mem_backLetters (List.mem_reverse.1 ha); omega))
    cases a.2
    · exact hc.inv_left
    · exact hc
  rw [← mul_assoc (natGen n (o + 1)), ← mul_assoc (natGen n (o + 1)), ← hg.eq,
    show g * natGen n (o + 1) * natGen n o * g⁻¹ * (natGen n (o + 1))⁻¹ =
      g * (natGen n (o + 1) * natGen n o * (natGen n (o + 1))⁻¹) * g⁻¹ by
      simp only [mul_assoc, hg.inv_inv.eq]]
  have hA : natGen n (o + 1) * natGen n o * (natGen n (o + 1) * natGen n (o + 1)) *
      (natGen n o)⁻¹ * (natGen n (o + 1))⁻¹ = natGen n o * natGen n o := by
    have hb := natGen_braid (n := n) (i := o) (by omega)
    rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
    simp only [mul_assoc] at hb ⊢
    calc _ = natGen n (o + 1) * (natGen n o * natGen n (o + 1)) * natGen n (o + 1) := by group
      _ = natGen n o * (natGen n (o + 1) * (natGen n o * natGen n (o + 1))) := by
        nth_rw 1 [← hb]; group
      _ = _ := by rw [← hb]
  simp only [handleLetters, BraidLine.shift, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append, Prod.map_apply, id_eq, letterProd_cons,
    letterProd_nil, cond_true, cond_false, mul_one, Nat.add_zero, pow_two]
  set a := natGen n o
  set b := natGen n (o + 1)
  calc _ = g * (b * a * (b * b) * a⁻¹ * b⁻¹ * (b * (a * a) * b⁻¹) *
        (b * a * (b * b) * a⁻¹ * b⁻¹)⁻¹ * (b * (a * a) * b⁻¹)⁻¹) * g⁻¹ := by group
    _ = _ := by rw [hA]; group

/-- **The model braid is the product of the letters of its pieces.** -/
theorem letterProd_piecesWord_seifertPieces (cs : List (List ℤ)) (h : ℕ)
    (hn : cs.flatten.length + 2 * h < n) :
    letterProd n (piecesWord 0 (seifertPieces cs h)).reverse =
      chainsBraid n cs 0 * handlesBraid n h cs.flatten.length := by
  have hc : ∀ (cs : List (List ℤ)) (o : ℕ), o + cs.flatten.length < n →
      letterProd n (piecesWord o (cs.map fun c => (c, chainLetters c.length))).reverse =
        chainsBraid n cs o := by
    intro cs
    induction cs with
    | nil => intro o _; simp [piecesWord, chainsBraid]
    | cons c cs ih =>
      intro o ho
      simp only [List.flatten_cons, List.length_append] at ho
      simp only [List.map_cons, piecesWord, chainsBraid, List.reverse_append, letterProd_append]
      rw [letterProd_insertLetters_chainLetters (by omega), ih _ (by omega)]
  have hh : ∀ (h o : ℕ), o + 2 * h < n →
      letterProd n (piecesWord o (List.replicate h ([0, 0], handleLetters))).reverse =
        handlesBraid n h o := by
    intro h
    induction h with
    | zero => intro o _; simp [piecesWord, handlesBraid]
    | succ h ih =>
      intro o ho
      simp only [List.replicate_succ, piecesWord, handlesBraid, List.reverse_append,
        letterProd_append]
      rw [letterProd_insertLetters_handleLetters (by omega)]
      exact congrArg (_ * ·) (ih (o + 2) (by omega))
  rw [seifertPieces, piecesWord_append, List.reverse_append, letterProd_append,
    hc cs 0 (by omega), List.flatMap_map, Nat.zero_add, List.flatMap_id', hh h _ hn]

/-- A word for the model braid whose letters, read backwards, are those of the pieces. -/
theorem exists_word_seifertBraid (cs : List (List ℤ)) (h : ℕ) :
    ∃ w : BraidWord (seifertStrands cs h), ofWord w = seifertBraid cs h ∧
      CableFormula.natLetters w.reverse = piecesWord 0 (seifertPieces cs h) := by
  have hl : ((seifertPieces cs h).flatMap (·.1)).length = cs.flatten.length + 2 * h := by
    simp [seifertPieces, List.length_flatten, List.flatMap_def, Function.comp_def,
      List.map_replicate, List.sum_replicate]
    omega
  refine ⟨CableFormula.toWord _ (piecesWord 0 (seifertPieces cs h)).reverse, ?_, ?_⟩
  · rw [ofWord_toWord, seifertBraid,
      letterProd_piecesWord_seifertPieces cs h (by simp only [seifertStrands]; omega)]
  · rw [show ∀ w : BraidWord (seifertStrands cs h),
        CableFormula.natLetters w.reverse = (CableFormula.natLetters w).reverse from
      fun w => by simp [CableFormula.natLetters, List.map_reverse],
      CableFormula.natLetters_toWord, List.reverse_reverse]
    intro a ha
    have := mem_piecesWord (fun p hp => mem_seifertPieces hp) (List.mem_reverse.1 ha)
    simp only [seifertStrands]
    omega

end BraidGroup

end Canon

end
