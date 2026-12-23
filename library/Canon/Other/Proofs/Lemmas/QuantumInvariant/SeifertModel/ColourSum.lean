import Canon.Other.Proofs.Lemmas.QuantumInvariant.SeifertModel.HandleValue

/-!
# The model braid of a Seifert manifold in the Kirby colour of a modular category

The sum over colourings by simple objects of the closed traces of the word of the model, weighted
by dimensions and twists to the framings, is a sum over the colour of the centre: each chain gives
a sum of Hopf link values along it, each handle the square of the dimension of the category, each
over the dimension of the centre.

## Main results

* `Canon.BraidLine.sum_lineTrace_piecesWord_seifertPieces`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.BraidLine

universe w v u

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsModularCategory k C] [Finite (SimpleClass C)]
  [IsFiniteSemisimpleSpherical k C] {ι : Type*} [Fintype ι]

omit [Field k] [IsAlgClosed k] in
private theorem flatMap_seifertPieces (cs : List (List ℤ)) (h : ℕ) :
    (seifertPieces cs h).flatMap (·.1) = cs.flatten ++ List.replicate (2 * h) 0 := by
  rw [seifertPieces, List.flatMap_append, List.flatMap_map, List.flatMap_id']
  congr 1
  induction h with
  | zero => rfl
  | succ h ih => rw [List.replicate_succ, List.flatMap_cons, ih, Nat.mul_succ]; rfl

/-- **The model in the Kirby colour.** -/
theorem sum_lineTrace_piecesWord_seifertPieces {J : ι → C} (hJ : IsSplittingFamily k J)
    (τ : ι → k) (G : List ℤ → ι → k) (hnil : ∀ b, G [] b = qdim k (J b))
    (hcons : ∀ c cs b, G (c :: cs) b =
      ∑ a, τ a ^ c * hopfLinkScalar k (J b) (J a) * G cs a)
    (cs : List (List ℤ)) (h : ℕ) :
    ∑ g : Fin (seifertStrands cs h) → ι,
        (∏ p, qdim k (J (g p)) * τ (g p) ^ seifertFraming cs p) *
          lineTrace k J (List.ofFn g) (piecesWord 0 (seifertPieces cs h)) =
      ∑ b, qdim k (J b) ^ 2 * ((∑ a, qdim k (J a) ^ 2) / qdim k (J b)) ^ (2 * h) *
        (cs.map fun c => G c b / qdim k (J b)).prod := by
  classical
  have := fun i => hJ.simple i
  have := simple_unit k (C := C)
  have hd : ∀ i, qdim k (J i) ≠ 0 := fun i => qdim_ne_zero (k := k) (J i) (id_nonzero _)
  set w : ι → ℤ → k := fun a c => qdim k (J a) * τ a ^ c
  set M := (seifertPieces cs h).flatMap (·.1)
  have hlen : seifertStrands cs h = M.length + 1 := by
    simp only [M, flatMap_seifertPieces, List.length_append, List.length_replicate,
      seifertStrands]
    omega
  have hsum : ∀ (N : ℕ) (hN : N = M.length + 1),
      ∑ g : Fin N → ι, (∏ p, qdim k (J (g p)) * τ (g p) ^ seifertFraming cs p) *
          lineTrace k J (List.ofFn g) (piecesWord 0 (seifertPieces cs h)) =
      ∑ b, qdim k (J b) * colourSum w M
        (fun L => lineTrace k J (b :: L) (piecesWord 0 (seifertPieces cs h))) := by
    intro N hN
    subst hN
    refine ((Fin.consEquiv fun _ => ι).sum_comp _).symm.trans ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [colourSum_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    show (∏ p, qdim k (J ((Fin.cons b g : Fin (M.length + 1) → ι) p)) * _) *
      lineTrace k J (List.ofFn (Fin.cons b g : Fin (M.length + 1) → ι)) _ = _
    rw [List.ofFn_cons, Fin.prod_univ_succ, mul_assoc]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ]
    rw [show seifertFraming cs 0 = 0 from rfl, zpow_zero, mul_one]
    congr 2
    refine Finset.prod_congr rfl fun j _ => ?_
    have hj : seifertFraming cs ((j : ℕ) + 1) = M[(j : ℕ)] := by
      show cs.flatten.getD j 0 = _
      simp only [M, flatMap_seifertPieces, List.getElem_append, List.getElem_replicate]
      split_ifs with hlt
      · exact List.getD_eq_getElem _ _ hlt
      · exact List.getD_eq_default _ _ (not_lt.1 hlt)
    simp only [w, hj]
    rfl
  rw [hsum _ hlen]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hps : ∀ p ∈ seifertPieces cs h, (∀ y ∈ p.2, y.1 < p.1.length) ∧
      ∀ B : List ι, B.length = p.1.length → top (b :: B) p.2 = b :: B := by
    intro p hp
    refine ⟨mem_seifertPieces hp, ?_⟩
    simp only [seifertPieces, List.mem_append, List.mem_map, List.mem_replicate] at hp
    rcases hp with ⟨c, -, rfl⟩ | ⟨-, rfl⟩
    · exact fun B _ => top_chainLetters _ _
    · intro B hB
      match B, hB with
      | [a, a'], _ => exact top_handleLetters b a a'
  have hall := colourSum_piecesWord w J b (hd b) (seifertPieces cs h) hps [] []
    (by simp) rfl
  simp only [List.append_nil, List.nil_append, List.length_nil] at hall
  rw [hall, lineTrace_singleton]
  have hchain : ∀ c : List ℤ, ∀ x,
      colourSum w c (fun B => lineTrace k J (x :: B) (chainLetters c.length)) = G c x := by
    intro c
    induction c with
    | nil => intro x; rw [hnil]; exact lineTrace_singleton J x
    | cons z c ih =>
      intro x
      rw [colourSum_chainLetters_cons w J hd x z c, hcons]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [ih a]
      simp only [w]
      field_simp [hd a]
  have hhandle : colourSum w [0, 0] (fun B => lineTrace k J (b :: B) handleLetters) =
      (∑ a, qdim k (J a) ^ 2) ^ 2 / qdim k (J b) := by
    rw [← sum_qdim_mul_lineTrace_handleLetters hJ b]
    simp [colourSum, w, Finset.mul_sum]
  simp only [seifertPieces, List.map_append, List.prod_append, List.map_map, List.map_replicate,
    List.prod_replicate, Function.comp_def, hchain, hhandle]
  rw [pow_mul, show (∑ a, qdim k (J a) ^ 2) ^ 2 / qdim k (J b) / qdim k (J b) =
    ((∑ a, qdim k (J a) ^ 2) / qdim k (J b)) ^ 2 by rw [div_pow, div_div, sq (qdim k (J b))]]
  ring

end Canon.BraidLine

end
