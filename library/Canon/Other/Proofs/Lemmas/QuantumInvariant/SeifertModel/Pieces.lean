import Canon.Other.Proofs.Lemmas.QuantumInvariant.LineConnectedSum
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SeifertModel.Word

/-!
# The traces of pieces hanging from the first strand

A word made of pieces on runs of strands, each carried next to the first strand, has as closed
trace the product of the traces of the pieces over powers of the dimension of the first colour, and
so has any weighted sum over the colours of the runs.

## Main definitions

* `Canon.BraidLine.lineTrace`: the closed trace, or zero if the word does not close up.
* `Canon.BraidLine.colourSum`: the weighted sum over the colours of a run.

## Main results

* `Canon.BraidLine.colourSum_piecesWord`
* `Canon.BraidLine.colourSum_chainLetters_cons`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.BraidLine

open SlicedTangle (swapAt)

universe w v u w' w''

variable {α : Type w'}

theorem top_upLetters : ∀ (l R : List α) (x : α),
    top (x :: (l ++ R)) (upLetters l.length) = l ++ x :: R := by
  intro l
  induction l using List.reverseRecOn with
  | nil => intro R x; rfl
  | append_singleton l a ih =>
    intro R x
    rw [List.length_append, List.length_singleton, upLetters, List.range_succ, List.map_append,
      top_append, List.append_assoc]
    show top (top (x :: (l ++ a :: R)) (upLetters l.length)) [(l.length, true)] = _
    rw [ih]
    simp [top, swapAt_split]

theorem top_backLetters : ∀ (l R : List α) (x : α),
    top (l ++ x :: R) (backLetters l.length) = x :: (l ++ R) := by
  intro l
  induction l using List.reverseRecOn with
  | nil => intro R x; rfl
  | append_singleton l a ih =>
    intro R x
    rw [List.length_append, List.length_singleton, backLetters, top, List.append_assoc,
      List.cons_append, List.nil_append, swapAt_split, ih]
    simp

theorem top_chainLetters : ∀ (l : ℕ) (L : List α), top L (chainLetters l) = L
  | 0, _ => rfl
  | l + 1, L => by
    show top (swapAt (swapAt L l) l) (chainLetters l) = L
    rw [SlicedTangle.swapAt_swapAt, top_chainLetters]

theorem top_handleLetters (x a b : α) : top [x, a, b] handleLetters = [x, a, b] := by
  simp [handleLetters, top, swapAt]

theorem chainLetters_succ : ∀ l : ℕ,
    chainLetters (l + 1) = shift 1 (chainLetters l) ++ [(0, true), (0, true)]
  | 0 => rfl
  | l + 1 => by
    conv_lhs => rw [chainLetters, chainLetters_succ l]
    simp [chainLetters, shift, Nat.add_comm]

theorem top_insertLetters (x : α) (l B R : List α) {q : List (ℕ × Bool)}
    (hq : ∀ y ∈ q, y.1 < B.length) (hq' : top (x :: B) q = x :: B) :
    top (x :: (l ++ B ++ R)) (insertLetters l.length q) = x :: (l ++ B ++ R) := by
  rw [insertLetters, top_append, top_append, List.append_assoc, top_upLetters, top_shift,
    ← List.cons_append, top_append_right (x :: B) R q (fun y hy => by simpa using hq y hy), hq',
    List.cons_append, top_backLetters]

/-- The model word carries every line of its length to itself. -/
theorem top_piecesWord_seifertPieces (cs : List (List ℤ)) (h : ℕ)
    (g : Fin (seifertStrands cs h) → α) :
    top (List.ofFn g) (piecesWord 0 (seifertPieces cs h)) = List.ofFn g := by
  have key : ∀ (ps : List (List ℤ × List (ℕ × Bool))),
      (∀ p ∈ ps, (∀ y ∈ p.2, y.1 < p.1.length) ∧
        ∀ (x : α) (B : List α), B.length = p.1.length → top (x :: B) p.2 = x :: B) →
      ∀ (x : α) (l M : List α), M.length = (ps.flatMap (·.1)).length →
        top (x :: (l ++ M)) (piecesWord l.length ps) = x :: (l ++ M) := by
    intro ps
    induction ps with
    | nil => intro _ x l M _; rfl
    | cons p ps ih =>
      intro hps x l M hM
      rw [List.flatMap_cons, List.length_append] at hM
      obtain ⟨B, R, rfl, hB⟩ : ∃ B R, M = B ++ R ∧ B.length = p.1.length :=
        ⟨M.take p.1.length, M.drop p.1.length, (List.take_append_drop _ _).symm, by
          rw [List.length_take]; omega⟩
      have h₁ := ih (fun q hq => hps q (List.mem_cons_of_mem _ hq)) x (l ++ B) R
        (by rw [List.length_append] at hM; omega)
      rw [List.length_append, hB, List.append_assoc] at h₁
      rw [piecesWord, top_append, h₁, ← List.append_assoc,
        top_insertLetters x l B R (fun y hy => hB ▸ (hps p (by simp)).1 y hy)
          ((hps p (by simp)).2 x B hB)]
  have hps : ∀ p ∈ seifertPieces cs h, (∀ y ∈ p.2, y.1 < p.1.length) ∧
      ∀ (x : α) (B : List α), B.length = p.1.length → top (x :: B) p.2 = x :: B := by
    intro p hp
    refine ⟨mem_seifertPieces hp, ?_⟩
    simp only [seifertPieces, List.mem_append, List.mem_map, List.mem_replicate] at hp
    rcases hp with ⟨c, -, rfl⟩ | ⟨-, rfl⟩
    · exact fun x B _ => top_chainLetters _ _
    · intro x B hB
      match B, hB with
      | [a, a'], _ => exact top_handleLetters x a a'
  obtain ⟨x, M, hxM⟩ : ∃ x M, List.ofFn g = x :: M := List.exists_cons_of_ne_nil fun e => by
    have := congrArg List.length e
    rw [List.length_ofFn, List.length_nil, seifertStrands] at this
    omega
  rw [hxM]
  refine key _ hps x [] M ?_
  have := congrArg List.length hxM
  rw [List.length_ofFn, List.length_cons, seifertStrands] at this
  rw [seifertPieces, List.flatMap_append, List.length_append, List.flatMap_map, List.flatMap_id']
  simp [List.flatMap_def, List.map_replicate, List.sum_replicate] at this ⊢
  omega

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [RibbonCategory C] {k : Type w} [Field k] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C]

open StateSum

open scoped Classical in
variable (k) in
/-- The trace of a closed word on a line, zero if the word does not carry the line to itself. -/
def lineTrace (f : α → C) (L : List α) (v : List (ℕ × Bool)) : k :=
  if h : top L v = L then closedTrace k f h else 0

theorem lineTrace_eq {f : α → C} {L : List α} {v : List (ℕ × Bool)} (h : top L v = L) :
    lineTrace k f L v = closedTrace k f h :=
  dif_pos h

/-- Isomorphic colours give the same trace, also for colours named through a map. -/
theorem lineTrace_map_of_iso {β : Type w''} (f : α → C) (g : β → C) (e : α → β)
    (φ : ∀ a, f a ≅ g (e a)) {L : List α} {v : List (ℕ × Bool)}
    (hv : ∀ y ∈ v, y.1 + 1 < L.length) (h : top L v = L) :
    lineTrace k f L v = lineTrace k g (L.map e) v := by
  have h' : top (L.map e) v = L.map e := by rw [top_map, h]
  rw [lineTrace_eq h, lineTrace_eq h', closedTrace_map g e h h', closedTrace, closedTrace]
  set c : ℕ → ∀ a, f a ⟶ g (e a) := fun _ a => (φ a).hom
  have e₁ : lineMap L c ≫ act (fun a => g (e a)) L v ≫
        eqToHom (congrArg (tensorList fun a => g (e a)) h) =
      (act f L v ≫ eqToHom (congrArg (tensorList f) h)) ≫ lineMap L c := by
    rw [← Category.assoc, lineMap_act L v hv c, Category.assoc, Category.assoc,
      lineMap_eqToHom h]
    rfl
  calc traceScalar k _ (act f L v ≫ eqToHom (congrArg (tensorList f) h))
      = traceScalar k _ ((act f L v ≫ eqToHom (congrArg (tensorList f) h)) ≫ lineMap L c ≫
          lineMap L fun _ a => (φ a).inv) := by
        simp [c, lineMap_comp, lineMap_id]
    _ = _ := by
        rw [← Category.assoc, ← e₁, Category.assoc, traceScalar_comp_comm]
        simp [c, lineMap_comp, lineMap_id]

/-- The trace of a closed word does not see where the word begins. -/
theorem lineTrace_rotate (f : α → C) {L : List α} {u v : List (ℕ × Bool)}
    (h : top L (u ++ v) = L) : lineTrace k f L (u ++ v) = lineTrace k f (top L u) (v ++ u) := by
  have e : top (top L u) v = L := (top_append L u v).symm.trans h
  have h' : top (top L u) (v ++ u) = top L u := by rw [top_append, e]
  rw [lineTrace_eq h, lineTrace_eq h', closedTrace_rotate f h h']

theorem lineTrace_cancel (f : α → C) (L : List α) (i : ℕ) (o : Bool) (v : List (ℕ × Bool)) :
    lineTrace k f L ((i, o) :: (i, !o) :: v) = lineTrace k f L v := by
  have e : top L ((i, o) :: (i, !o) :: v) = top L v := by
    show top (swapAt (swapAt L i) i) v = _
    rw [SlicedTangle.swapAt_swapAt]
  by_cases h : top L v = L
  · rw [lineTrace_eq (e.trans h), lineTrace_eq h, closedTrace_cancel]
  · rw [lineTrace, lineTrace, dif_neg h, dif_neg (by rwa [e])]

theorem lineTrace_cancel_up : ∀ (o : ℕ) (f : α → C) (L : List α) (v : List (ℕ × Bool)),
    top L v = L → lineTrace k f L (upLetters o ++ backLetters o ++ v) = lineTrace k f L v
  | 0, _, _, _, _ => by simp [upLetters, backLetters]
  | o + 1, f, L, v, h => by
    have hid : ∀ (o : ℕ) (L : List α), top L (upLetters o ++ backLetters o) = L := by
      intro o
      induction o with
      | zero => exact fun L => rfl
      | succ o ih =>
        intro L
        rw [upLetters, List.range_succ, List.map_append, List.append_assoc, top_append]
        show top (swapAt (swapAt (top L (upLetters o)) o) o) (backLetters o) = L
        rw [SlicedTangle.swapAt_swapAt, ← top_append, ih]
    have hW : top L (upLetters o ++ ((o, true) :: (o, !true) :: (backLetters o ++ v))) = L := by
      rw [top_append]
      show top (swapAt (swapAt (top L (upLetters o)) o) o) (backLetters o ++ v) = L
      rw [SlicedTangle.swapAt_swapAt, ← top_append, ← List.append_assoc, top_append, hid, h]
    have hW' : top L (upLetters o ++ (backLetters o ++ v)) = L := by
      rw [← List.append_assoc, top_append, hid, h]
    calc lineTrace k f L (upLetters (o + 1) ++ backLetters (o + 1) ++ v)
        = lineTrace k f L (upLetters o ++ ((o, true) :: (o, !true) :: (backLetters o ++ v))) := by
          simp [upLetters, backLetters, List.range_succ]
      _ = lineTrace k f (top L (upLetters o)) (backLetters o ++ v ++ upLetters o) := by
          rw [lineTrace_rotate f hW, List.cons_append, List.cons_append, lineTrace_cancel]
      _ = lineTrace k f L (upLetters o ++ backLetters o ++ v) := by
          rw [← lineTrace_rotate f hW', List.append_assoc]
      _ = _ := lineTrace_cancel_up o f L v h

/-- **A piece comes off the first strand.** -/
theorem lineTrace_insertLetters_mul_qdim (f : α → C) (x : α) [HasScalarEnd_o k (f x)]
    (l B : List α) {q v : List (ℕ × Bool)} (hq : ∀ y ∈ q, y.1 < B.length)
    (hq' : top (x :: B) q = x :: B) (hv : ∀ y ∈ v, y.1 < l.length)
    (hv' : top (x :: l) v = x :: l) :
    lineTrace k f (x :: (l ++ B)) (insertLetters l.length q ++ v) * qdim k (f x) =
      lineTrace k f (x :: l) v * lineTrace k f (x :: B) q := by
  have hvB : top (x :: (l ++ B)) v = x :: (l ++ B) := by
    rw [← List.cons_append, top_append_right _ _ _ (fun y hy => by simpa using hv y hy), hv']
  have hi : top (x :: (l ++ B)) (insertLetters l.length q) = x :: (l ++ B) := by
    simpa using top_insertLetters x l B [] hq hq'
  set W := backLetters l.length ++ v ++ upLetters l.length
  have hW : ∀ y ∈ W, y.1 < l.length := by
    intro y hy
    simp only [W, List.mem_append] at hy
    rcases hy with (hy | hy) | hy
    exacts [mem_backLetters hy, hv y hy, mem_upLetters hy]
  have hu : top (x :: l) (upLetters l.length) = l ++ [x] := by simpa using top_upLetters l [] x
  have hb : top (l ++ [x]) (backLetters l.length) = x :: l := by
    simpa using top_backLetters l [] x
  have hW' : top (l ++ [x]) W = l ++ [x] := by
    simp only [W, top_append, hb, hv', hu]
  have hA : top (x :: (l ++ B)) (upLetters l.length ++
      (shift l.length q ++ (backLetters l.length ++ v))) = x :: (l ++ B) := by
    rw [← List.append_assoc, ← List.append_assoc]
    show top _ (insertLetters l.length q ++ v) = _
    rw [top_append, hi, hvB]
  have hB : top (l ++ x :: B) (shift l.length q ++ W) = l ++ x :: B := by
    have e : l ++ x :: B = (l ++ [x]) ++ B := by simp
    rw [top_append, top_shift, hq', e, top_append_right _ _ _
      (fun y hy => by have := hW y hy; simp; omega), hW']
  have hB' : top (l ++ x :: B) (W ++ shift l.length q) = l ++ x :: B := by
    have e : l ++ x :: B = (l ++ [x]) ++ B := by simp
    rw [top_append, e, top_append_right _ _ _
      (fun y hy => by have := hW y hy; simp; omega), hW', ← e, top_shift, hq']
  have e₁ : lineTrace k f (x :: (l ++ B)) (insertLetters l.length q ++ v) =
      lineTrace k f (l ++ x :: B) (W ++ shift l.length q) := by
    rw [insertLetters, List.append_assoc, List.append_assoc, lineTrace_rotate f hA, top_upLetters,
      List.append_assoc, List.append_assoc, ← List.append_assoc (backLetters _),
      lineTrace_rotate f hB, top_shift, hq']
  have e₂ : lineTrace k f (l ++ [x]) W = lineTrace k f (x :: l) v := by
    have h₁ : top (x :: l) (v ++ (upLetters l.length ++ backLetters l.length)) = x :: l := by
      rw [top_append, hv', top_append, hu, hb]
    show lineTrace k f (l ++ [x]) (backLetters l.length ++ v ++ upLetters l.length) = _
    rw [List.append_assoc, lineTrace_rotate f (by rw [← List.append_assoc]; exact hW'), hb,
      List.append_assoc, lineTrace_rotate f h₁, hv', lineTrace_cancel_up _ f _ _ hv']
  rw [e₁, lineTrace_eq hB', closedTrace_append_mul_qdim f l B x hW hW' hq' hB', ← e₂,
    lineTrace_eq hW', lineTrace_eq hq']

/-- A strand by itself has the trace of its identity, its dimension. -/
theorem lineTrace_singleton (f : α → C) (x : α) :
    lineTrace k f [x] [] = qdim k (f x) := by
  have h : top [x] [] = [x] := rfl
  rw [lineTrace_eq h, ← traceScalar_id]
  unfold closedTrace
  have e : act f [x] [] ≫ eqToHom (congrArg (tensorList f) h) =
      (ρ_ (f x)).hom ≫ 𝟙 (f x) ≫ (ρ_ (f x)).inv := by
    show 𝟙 _ ≫ 𝟙 _ = _
    rw [Category.id_comp, Category.id_comp, Iso.hom_inv_id]
    rfl
  refine (congrArg (traceScalar k _) e).trans ((traceScalar_comp_comm _ _).trans ?_)
  simp

/-- Two strands clasped have the value of the Hopf link. -/
theorem lineTrace_clasp (f : α → C) (x a : α) :
    lineTrace k f [x, a] [(0, true), (0, true)] = hopfLinkScalar k (f x) (f a) := by
  have h : top [x, a] [(0, true), (0, true)] = [x, a] := rfl
  rw [lineTrace_eq h]
  unfold closedTrace
  have e : act f [x, a] [(0, true), (0, true)] ≫ eqToHom (congrArg (tensorList f) h) =
      (whiskerLeftIso (f x) (ρ_ (f a))).hom ≫ ((β_ (f x) (f a)).hom ≫ (β_ (f a) (f x)).hom) ≫
        (whiskerLeftIso (f x) (ρ_ (f a))).inv := by
    show (((α_ _ _ _).inv ≫ (β_ _ _).hom ▷ 𝟙_ C ≫ (α_ _ _ _).hom) ≫
      ((α_ _ _ _).inv ≫ (β_ _ _).hom ▷ 𝟙_ C ≫ (α_ _ _ _).hom) ≫ 𝟙 _) ≫ 𝟙 _ = _
    simp only [Category.comp_id, whiskerLeftIso_hom, whiskerLeftIso_inv]
    monoidal
  have key : ∀ {U V : C} (i : U ≅ V) (g : V ⟶ V),
      traceScalar k U (i.hom ≫ g ≫ i.inv) = traceScalar k V g := fun i g => by
    rw [traceScalar_comp_comm, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact (congrArg (traceScalar k _) e).trans (key _ _)

/-- A chain hanging from a strand splits off its first clasp. -/
theorem lineTrace_chainLetters_cons_mul_qdim (f : α → C) (x a : α) [HasScalarEnd_o k (f a)]
    (R : List α) :
    lineTrace k f (x :: a :: R) (chainLetters (R.length + 1)) * qdim k (f a) =
      hopfLinkScalar k (f x) (f a) * lineTrace k f (a :: R) (chainLetters R.length) := by
  have hq : top (a :: R) (chainLetters R.length) = a :: R := top_chainLetters _ _
  have hs : top (x :: a :: R) (shift 1 (chainLetters R.length)) = x :: a :: R := by
    rw [top_shift_one, hq]
  have h : top (x :: a :: R) ([(0, true), (0, true)] ++ shift [x].length (chainLetters R.length)) =
      x :: a :: R := by
    rw [top_append]
    exact hs
  have h₁ : top (x :: a :: R) (shift 1 (chainLetters R.length) ++ [(0, true), (0, true)]) =
      x :: a :: R := by
    rw [top_append, hs]
    rfl
  have key := closedTrace_append_mul_qdim (k := k) f [x] R a (v := [(0, true), (0, true)])
    (fun y hy => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
                    rcases hy with rfl | rfl <;> simp) rfl hq h
  rw [chainLetters_succ, lineTrace_rotate f h₁, hs]
  rw [← lineTrace_clasp f x a, lineTrace_eq hq, lineTrace_eq (L := [x, a]) rfl]
  exact (congrArg (· * _) (lineTrace_eq h)).trans key

variable {ι : Type w'} [Fintype ι] (w : ι → ℤ → k)

/-- The sum over the colours of a run of strands, weighted colour by colour. -/
def colourSum : List ℤ → (List ι → k) → k
  | [], G => G []
  | c :: cs, G => ∑ a, w a c * colourSum cs fun L => G (a :: L)

omit [Field k] [Fintype ι] in
private theorem consEquiv_eq {m : ℕ} (a : ι) (g : Fin m → ι) :
    List.ofFn (Fin.cons a g : Fin (m + 1) → ι) = a :: List.ofFn g := by
  rw [List.ofFn_succ]
  simp

theorem colourSum_eq_sum : ∀ (cs : List ℤ) (G : List ι → k),
    colourSum w cs G =
      ∑ g : Fin cs.length → ι, (∏ j, w (g j) cs[(j : ℕ)]) * G (List.ofFn g)
  | [], G => by simp [colourSum]
  | c :: cs, G => by
    refine Eq.trans ?_ ((Fin.consEquiv fun _ => ι).sum_comp _)
    rw [colourSum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [colourSum_eq_sum cs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [show (Fin.consEquiv fun _ : Fin (cs.length + 1) => ι) (a, g) = Fin.cons a g from rfl,
      consEquiv_eq, ← mul_assoc]
    congr 1
    simp only [List.length_cons, Fin.prod_univ_succ]
    simp

theorem colourSum_congr : ∀ (cs : List ℤ) {G G' : List ι → k},
    (∀ L, L.length = cs.length → G L = G' L) → colourSum w cs G = colourSum w cs G'
  | [], _, _, h => h [] rfl
  | _ :: cs, _, _, h => Finset.sum_congr rfl fun _ _ =>
    congrArg _ (colourSum_congr cs fun _ hL => h _ (congrArg (· + 1) hL))

theorem colourSum_append : ∀ (cs cs' : List ℤ) (G : List ι → k),
    colourSum w (cs ++ cs') G = colourSum w cs fun L => colourSum w cs' fun L' => G (L ++ L')
  | [], _, _ => rfl
  | _ :: cs, cs', _ => Finset.sum_congr rfl fun _ _ =>
    congrArg _ (colourSum_append cs cs' _)

theorem colourSum_mul : ∀ (cs : List ℤ) (G : List ι → k) (r : k),
    colourSum w cs G * r = colourSum w cs fun L => G L * r
  | [], _, _ => rfl
  | c :: cs, G, r => by
    rw [colourSum, colourSum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by rw [mul_assoc, colourSum_mul cs]

/-- **Pieces hanging from the first strand, summed over colours,** multiply, a power of its
dimension apart. -/
theorem colourSum_piecesWord (f : ι → C) (x : ι) [HasScalarEnd_o k (f x)]
    (hd : qdim k (f x) ≠ 0) : ∀ (ps : List (List ℤ × List (ℕ × Bool))),
    (∀ p ∈ ps, (∀ y ∈ p.2, y.1 < p.1.length) ∧
      ∀ B : List ι, B.length = p.1.length → top (x :: B) p.2 = x :: B) →
    ∀ (l : List ι) (v : List (ℕ × Bool)), (∀ y ∈ v, y.1 < l.length) →
      top (x :: l) v = x :: l →
    colourSum w (ps.flatMap (·.1))
        (fun L => lineTrace k f (x :: (l ++ L)) (piecesWord l.length ps ++ v)) =
      lineTrace k f (x :: l) v * (ps.map fun p =>
        (colourSum w p.1 fun B => lineTrace k f (x :: B) p.2) / qdim k (f x)).prod
  | [], _, l, v, _, _ => by simp [colourSum, piecesWord]
  | p :: ps, hps, l, v, hv, hv' => by
    obtain ⟨⟨hp, hp'⟩, hps'⟩ := List.forall_mem_cons.1 hps
    rw [List.flatMap_cons, colourSum_append]
    have step : ∀ B : List ι, B.length = p.1.length →
        colourSum w (ps.flatMap (·.1)) (fun L =>
          lineTrace k f (x :: (l ++ (B ++ L))) (piecesWord l.length (p :: ps) ++ v)) =
        lineTrace k f (x :: B) p.2 * (lineTrace k f (x :: l) v / qdim k (f x) *
          (ps.map fun p => (colourSum w p.1 fun B => lineTrace k f (x :: B) p.2) /
            qdim k (f x)).prod) := by
      intro B hB
      have hbound : ∀ y ∈ insertLetters l.length p.2 ++ v, y.1 < (l ++ B).length := by
        intro y hy
        rw [List.length_append, hB]
        simp only [insertLetters, List.mem_append, List.mem_map] at hy
        rcases hy with ((hy | ⟨z, hz, rfl⟩) | hy) | hy
        · have := mem_upLetters hy; omega
        · have := hp z hz; simp only [Prod.map_fst]; omega
        · have := mem_backLetters hy; omega
        · have := hv y hy; omega
      have htop : top (x :: (l ++ B)) (insertLetters l.length p.2 ++ v) = x :: (l ++ B) := by
        rw [top_append, show top (x :: (l ++ B)) (insertLetters l.length p.2) = x :: (l ++ B) by
            simpa using top_insertLetters x l B [] (fun y hy => hB ▸ hp y hy) (hp' B hB),
          ← List.cons_append, top_append_right _ _ _ (fun y hy => by simpa using hv y hy), hv']
      have ih := colourSum_piecesWord f x hd ps hps' (l ++ B) _ hbound htop
      simp only [piecesWord, List.append_assoc, List.length_append, hB] at ih ⊢
      rw [ih, ← mul_div_cancel_right₀
        (lineTrace k f (x :: (l ++ B)) (insertLetters l.length p.2 ++ v)) hd,
        lineTrace_insertLetters_mul_qdim f x l B (fun y hy => hB ▸ hp y hy) (hp' B hB) hv hv']
      ring
    rw [colourSum_congr w p.1 step, ← colourSum_mul, List.map_cons, List.prod_cons]
    ring

/-- The weighted sum over a chain, by its first component. -/
theorem colourSum_chainLetters_cons (f : ι → C) [∀ a, HasScalarEnd_o k (f a)]
    (hd : ∀ a, qdim k (f a) ≠ 0) (x : ι) (c : ℤ) (cs : List ℤ) :
    colourSum w (c :: cs) (fun B => lineTrace k f (x :: B) (chainLetters (c :: cs).length)) =
      ∑ a, w a c / qdim k (f a) * hopfLinkScalar k (f x) (f a) *
        colourSum w cs fun B => lineTrace k f (a :: B) (chainLetters cs.length) := by
  refine Finset.sum_congr rfl fun a _ => ?_
  have step : ∀ L : List ι, L.length = cs.length →
      lineTrace k f (x :: a :: L) (chainLetters (c :: cs).length) =
        lineTrace k f (a :: L) (chainLetters cs.length) *
          (hopfLinkScalar k (f x) (f a) / qdim k (f a)) := by
    intro L hL
    rw [List.length_cons, ← hL, mul_div, eq_div_iff (hd a),
      lineTrace_chainLetters_cons_mul_qdim, mul_comm]
  rw [colourSum_congr w cs step, ← colourSum_mul]
  ring

end Canon.BraidLine

end
