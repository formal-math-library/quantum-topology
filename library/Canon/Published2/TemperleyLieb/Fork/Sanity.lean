/-
The trivalent vertex as the diagram without turning strands, and the states of small trees.
-/
import Canon.Published2.ClaspedWeb
import Canon.Published2.TemperleyLieb.Bend
import Canon.Published2.TemperleyLieb.Fork
import Canon.Skein.TQFT.ColouringBasisVector.ClaspedUniqueness

/-!
# Tests of the trivalent vertex and of the states of trees
-/

namespace Published2.TemperleyLieb.ForkSanity

open ClaspedWeb Spider TemperleyLiebB

variable {a b c m n : ℕ}

/-- The edge of a trivalent vertex at a boundary point: `0` for the edge below, `1` and `2` for the
edges above, the first of which has the colour `a`. -/
def edgeAt (a : ℕ) : Fin m ⊕ Fin n → Fin 3 :=
  Sum.elim (fun _ => 0) fun y => if (y : ℕ) < a then 1 else 2

private theorem edgeAt_cast {m' n' : ℕ} (hm : m = m') (hn : n = n') (D : Diagram m n)
    (h : ∀ x, edgeAt a (D.1 x) ≠ edgeAt a x) (x : Fin m' ⊕ Fin n') :
    edgeAt a ((cast (congrArg₂ Diagram hm hn) D).1 x) ≠ edgeAt a x := by
  subst hm hn
  exact h x

private theorem edgeAt_model (i j k : ℕ) (x : Fin (j + 0 + k) ⊕ Fin (j + (i + i) + k)) :
    edgeAt (j + i) ((((Diagram.id j).tensor (Diagram.rainbowCup i)).tensor (Diagram.id k)).1 x) ≠
      edgeAt (j + i) x := by
  obtain ⟨w, rfl⟩ := (tensorEquiv _ _ _ _).surjective x
  change edgeAt _ (tensorPartner (tensorPartner (idPartner j) (rainbowCupPartner i))
    (idPartner k) _) ≠ _
  rw [tensorPartner_apply]
  rcases w with w | z | z
  · obtain ⟨w, rfl⟩ := (tensorEquiv _ _ _ _).surjective w
    rw [Sum.map_inl, tensorPartner_apply]
    have h := Fin.val_rev (n := i + i)
    rcases w with (z | z) | (z | z) <;> have := z.isLt <;>
      simp only [Sum.map_inl, Sum.map_inr, idPartner, rainbowCupPartner, Sum.swap_inl, Sum.swap_inr,
        tensorEquiv_inl_inl, tensorEquiv_inl_inr, tensorEquiv_inr_inl, tensorEquiv_inr_inr, edgeAt,
        Sum.elim_inl, Sum.elim_inr, Fin.val_castAdd, Fin.val_natAdd, h] <;>
      first | omega | (split_ifs <;> omega)
  all_goals
    simp only [Sum.map_inr, idPartner, Sum.swap_inl, Sum.swap_inr, tensorEquiv_inr_inl,
      tensorEquiv_inr_inr, edgeAt, Sum.elim_inl, Sum.elim_inr, Fin.val_natAdd]
    split_ifs <;> omega

/-- No strand of a trivalent vertex turns back to its own edge. -/
theorem fork_edgeAt (ha : a ≤ b + c) (hb : b ≤ a + c) (hc : c ≤ a + b) (he : Even (a + b + c))
    (x : Fin c ⊕ Fin (a + b)) : edgeAt a ((fork ha hb hc he).1 x) ≠ edgeAt a x := by
  obtain ⟨n, hn⟩ := he
  refine edgeAt_cast (by omega) (by omega) _ (fun x => ?_) x
  have h : (a + c - b) / 2 + (a + b - c) / 2 = a := by omega
  have := edgeAt_model ((a + b - c) / 2) ((a + c - b) / 2) ((b + c - a) / 2) x
  rwa [h] at this

private theorem exists_boundaryPos {N : ℕ} (h : m + n = N) (D : Diagram m n) (p : Fin N) :
    ∃ x, boundaryPos x = p ∧ boundaryPos (D.1 x) = ((rowMatching D).cast h).partner p := by
  subst h
  let e : Fin m ⊕ Fin n ≃ Fin (m + n) :=
    (Equiv.sumCongr (Equiv.refl _) Fin.revPerm).trans finSumFinEquiv
  have he (x : Fin m ⊕ Fin n) : (e x : ℕ) = boundaryPos x := by
    rcases x with i | j
    · rfl
    · change m + (Fin.rev j : ℕ) = m + (n - 1 - j)
      rw [Fin.val_rev]
      omega
  refine ⟨e.symm p, by rw [← he, e.apply_symm_apply], ?_⟩
  rw [← he]
  rfl

/-- The row of a crossingless diagram without turning strands is a basis web of the clasped web
space with the clasps `c`, `b`, `a`. -/
theorem isClasped_rowMatching (D : Diagram c (a + b)) (hD : ∀ x, edgeAt a (D.1 x) ≠ edgeAt a x)
    (h : c + (a + b) = [c, b, a].sum) : (rowMatching D).cast h ∈ basisWebs [c, b, a] := by
  rintro p ⟨l, hl, h1, h2, h3, h4⟩
  obtain ⟨x, hx, hy⟩ := exists_boundaryPos h D p
  rw [← hx] at h1 h3
  rw [← hy] at h2 h4
  refine hD x ?_
  generalize D.1 x = y at h2 h4
  simp only [List.length_cons, List.length_nil] at hl
  interval_cases l <;> rcases x with x | x <;> rcases y with y | y <;>
    simp only [List.take, List.sum_cons, List.sum_nil, boundaryPos, edgeAt, Sum.elim_inl,
      Sum.elim_inr] at * <;>
    first | omega | (split_ifs <;> omega)

/-- The trivalent vertex is the only crossingless diagram without a strand that turns back to its
own edge. -/
theorem eq_fork_iff (ha : a ≤ b + c) (hb : b ≤ a + c) (hc : c ≤ a + b) (he : Even (a + b + c))
    (D : Diagram c (a + b)) : D = fork ha hb hc he ↔ ∀ x, edgeAt a (D.1 x) ≠ edgeAt a x := by
  refine ⟨fun h => h ▸ fork_edgeAt ha hb hc he, fun hD => rowMatching.injective ?_⟩
  have h : c + (a + b) = [c, b, a].sum := by simp [add_comm]
  obtain ⟨w, -, hw⟩ := (CrossinglessMatching.existsUnique_isClasped_iff c b a).2
    ⟨by omega, by omega, by omega, by rwa [show c + b + a = a + b + c by omega]⟩
  have h1 := (hw _ (isClasped_rowMatching D hD h)).trans
    (hw _ (isClasped_rowMatching _ (fork_edgeAt ha hb hc he) h)).symm
  revert h1
  generalize [c, b, a].sum = N at h
  subst h
  exact id

/-- The vertex with the colours `1` below and `1`, `2` above: the second edge has one strand to each
of the two others. -/
theorem fork_one_two : (fork (a := 1) (b := 2) (c := 1) (by decide) (by decide) (by decide)
    (by decide)).1 = Sum.elim ![Sum.inr 2] ![Sum.inr 1, Sum.inr 0, Sum.inl 0] := by
  decide

/-- The vertex whose upper colours add up to the lower one consists of vertical strands. -/
theorem fork_add (a b : ℕ) :
    fork (a := a) (b := b) (c := a + b) (by omega) (by omega) le_rfl (by simp) =
      Diagram.id (a + b) := by
  refine ((eq_fork_iff _ _ _ _ _).2 ?_).symm
  rintro (x | x)
  · change edgeAt a (Sum.inr x) ≠ 0
    simp only [edgeAt, Sum.elim_inr]
    split_ifs <;> decide
  · change 0 ≠ edgeAt a (Sum.inr x)
    simp only [edgeAt, Sum.elim_inr]
    split_ifs <;> decide

/-- A tree with a root of colour `1` and leaves of the colours `1` and `2`. -/
def small : ColouredTree 1 3 :=
  .vertex (a := 1) (b := 2) (by decide) (by decide) (by decide) (by decide) (.edge 1) (.edge 2)

/-- Two such trees on top of each other are a cap, a cup and a vertical strand. -/
theorem glue_small : small.glue small = Diagram.cupCap 0 (by decide) := by
  decide

/-- Such a tree and an edge, joined at a vertex whose root edge has the colour `0`: the two strands
of the leaf of colour `2` end in the two neighbouring leaves. -/
theorem state_small : (ColouredTree.vertex (a := 1) (b := 1) (c := 0) (by decide) (by decide)
    (by decide) (by decide) small (.edge 1)).state.1 =
      Sum.elim finZeroElim ![Sum.inr 1, Sum.inr 0, Sum.inr 3, Sum.inr 2] := by
  decide

/-- An edge of colour `2` may split into two edges of colour `1`. -/
theorem exists_vertex : ∃ t : ColouredTree 2 2, t ≠ .edge 2 :=
  ⟨.vertex (a := 1) (b := 1) (by decide) (by decide) (by decide) (by decide) (.edge 1) (.edge 1),
    nofun⟩

/-- The colours of the leaves of a tree have the parity of the root, and their sum is not less. -/
theorem even_and_le : ∀ {c n : ℕ}, ColouredTree c n → Even (c + n) ∧ c ≤ n
  | _, _, .edge c => ⟨⟨c, rfl⟩, le_rfl⟩
  | _, _, .vertex ha hb hc he l r => by
    obtain ⟨⟨i, hi⟩, hl⟩ := even_and_le l
    obtain ⟨⟨j, hj⟩, hr⟩ := even_and_le r
    obtain ⟨k, hk⟩ := he
    exact ⟨Nat.even_iff.2 (by omega), by omega⟩

/-- Gluing with the tree of one edge gives the state of a tree. -/
theorem glue_edge (t : ColouredTree c n) : (ColouredTree.edge c).glue t = t.state := by
  rw [ColouredTree.glue, ColouredTree.state, Diagram.flip_id, Diagram.id_comp]

/-- Exchanging the two trees reflects the diagram. -/
theorem flip_glue (s : ColouredTree c m) (t : ColouredTree c n) : (s.glue t).flip = t.glue s := by
  rw [ColouredTree.glue, Diagram.flip_comp, Diagram.flip_flip, ColouredTree.glue]


/-- Every colouring of the bottom points extends to the top points. -/
private def IsThrough (D : Diagram m n) : Prop :=
  ∀ X : Fin m → Bool, ∃ Y : Fin n → Bool, Compat D.1 (Sum.elim X Y)

private theorem isThrough_fork (ha : a ≤ b + c) (hb : b ≤ a + c) (hc : c ≤ a + b)
    (he : Even (a + b + c)) : IsThrough (fork ha hb hc he) := by
  intro X
  refine ⟨fun y => Sum.elim X (fun _ => false) ((fork ha hb hc he).1 (Sum.inr y)), ?_⟩
  have h1 := (fork ha hb hc he).2.1
  rintro (x | y)
  · have := fork_edgeAt ha hb hc he (Sum.inl x)
    rcases h : (fork ha hb hc he).1 (Sum.inl x) with x' | y
    · rw [h] at this
      exact absurd rfl this
    · simp only [Sum.elim_inl, Sum.elim_inr]
      rw [← h, h1]
      rfl
  · rcases h : (fork ha hb hc he).1 (Sum.inr y) with x | y'
    · simp only [Sum.elim_inl, Sum.elim_inr, h]
    · simp only [Sum.elim_inr, h]
      rw [← h, h1]
      rfl

private theorem isThrough_tensor {m' n' : ℕ} {D : Diagram m n} {E : Diagram m' n'}
    (hD : IsThrough D) (hE : IsThrough E) : IsThrough (D.tensor E) := by
  intro X
  obtain ⟨Y, hY⟩ := hD fun i => X (Fin.castAdd m' i)
  obtain ⟨Y', hY'⟩ := hE fun i => X (Fin.natAdd m i)
  refine ⟨Fin.append Y Y', (forall_tensorPartner_elim_iff D.1 E.1 X _).2 ?_⟩
  simp only [Fin.append_left, Fin.append_right]
  exact ⟨hY, hY'⟩

private theorem isThrough_comp {D : Diagram a m} {E : Diagram m n} (hD : IsThrough D)
    (hE : IsThrough E) : IsThrough (D.comp E) := by
  intro X
  obtain ⟨Y, hY⟩ := hD X
  obtain ⟨Z, hZ⟩ := hE Y
  refine ⟨Z, ?_⟩
  have h := congrFun₂ (colMatrix_mul (C := Bool) D.isPairing E.isPairing) X Z
  by_contra hn
  change ¬Compat (stack D.1 E.1).1 _ at hn
  rw [Matrix.smul_apply, colMatrix, wt, if_neg hn, smul_zero, Matrix.mul_apply,
    Finset.sum_eq_zero_iff] at h
  have := h Y (Finset.mem_univ Y)
  rw [colMatrix, colMatrix, wt, wt, if_pos hY, if_pos hZ] at this
  exact one_ne_zero this

private theorem isThrough_state : ∀ {c n : ℕ} (t : ColouredTree c n), IsThrough t.state
  | _, _, .edge c => fun X => ⟨X, (forall_idPartner_iff _).2 fun _ => rfl⟩
  | _, _, .vertex ha hb hc he l r => isThrough_comp (isThrough_fork ha hb hc he)
      (isThrough_tensor (isThrough_state l) (isThrough_state r))

/-- No circle closes when two trees are glued. -/
theorem loops_glue (s : ColouredTree c m) (t : ColouredTree c n) :
    s.state.flip.loops t.state = 0 := by
  have h1 (i : Fin c) : (t.state.1 (Sum.inl i)).isRight := by
    rcases h : t.state.1 (Sum.inl i) with j | j
    · obtain ⟨Y, hY⟩ := isThrough_state t fun k => decide (k = i)
      have := hY (Sum.inl i)
      rw [h] at this
      have h2 := t.state.2.2.1 (Sum.inl i)
      rw [h] at h2
      simp at this
      exact absurd (congrArg _ this) h2
    · rfl
  have h := congrFun₂ (colMatrix_mul (C := Bool) s.state.flip.isPairing t.state.isPairing)
    (fun _ => true) fun _ => true
  rw [Matrix.smul_apply, colMatrix_const, Matrix.mul_apply, Finset.sum_eq_single fun _ => true,
    colMatrix_const, colMatrix_const, Fintype.card_bool, smul_eq_mul, mul_one, mul_one] at h
  · exact (Nat.pow_eq_one.1 h.symm).resolve_left (show ¬2 = 1 by decide)
  · intro Y _ hY
    rw [colMatrix, colMatrix, wt, wt, if_neg (c := Compat t.state.1 _), mul_zero]
    refine fun h => hY (funext fun i => ?_)
    have := h (Sum.inl i)
    obtain ⟨j, hj⟩ := Sum.isRight_iff.1 (h1 i)
    rw [hj] at this
    exact this.symm
  · exact fun h => absurd (Finset.mem_univ _) h

end Published2.TemperleyLieb.ForkSanity
