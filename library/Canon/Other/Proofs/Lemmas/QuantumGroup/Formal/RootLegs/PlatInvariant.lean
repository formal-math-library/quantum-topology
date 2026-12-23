import Canon.Other.Proofs.Lemmas.Knot.Tangle.SerpentineMinima
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootLegs.LineValue

/-!
# The universal invariant of a serpentine bottom tangle

The bead calculus is run along the word of a serpentine bottom tangle: the minima give no beads,
the crossings of the braid give its value on the positions of the line, and the maxima join the
positions pairwise, the component of a pair being that of its block. So the invariant is the block
product of the caps of the pairs of the value of the braid.

## Main statements

* `Canon.FormalQuantumGroup.rootUniversalInvariant_serpentine`
-/

open scoped TensorProduct
open PowerSeries Canon.LegMerge

noncomputable section

namespace Canon

namespace FormalQuantumGroup

open SlicedTangle SlicedTangle.StrandTrace
open BottomTangleDiagram (bottomEnds)

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [CommRing k] [Algebra ℚ k]
  {D : CartanDatum I} {d : I → kˣ} {w : List I} (h : IsStandardData D d w) {m n N : ℕ}
  {s : List (TangleEnd Unit)}

omit [Algebra ℚ k] [Fintype I] [DecidableEq I] in
theorem appendPiece_one {m : ℕ} :
    BeadCalculus.appendPiece k (1 : TensorAlgebra k (Polynomial (Free I k)))
        (PiTensorProduct.tprod k fun _ : Fin m ↦ 1) = PiTensorProduct.tprod k fun _ ↦ 1 := by
  simp [BeadCalculus.appendPiece]

/-- Minima run from right to left give no beads; two points of the line on one piece are
neighbours. -/
theorem runWord_cups : ∀ {t u : List (TangleEnd Unit)} (v : List (Slice Unit (NoCoupon Unit)))
    (hv : IsPath t v u) (x : CalculusStage I k s t),
    (∀ y ∈ v, ∃ l a r, y = ⟨l, .cup a, r⟩ ∧ a.2 = true ∧ Odd l.length) →
    (∀ J, x.2 J = PiTensorProduct.tprod k fun _ ↦ 1) →
    (∀ q r : Fin t.length, (q : ℕ) < r → x.1.top q = x.1.top r →
      Odd (q : ℕ) ∧ (r : ℕ) = q + 1) →
    (∀ J, (runWord h v hv x).2 J = PiTensorProduct.tprod k fun _ ↦ 1) ∧
      ∀ q r : Fin u.length, (q : ℕ) < r → (runWord h v hv x).1.top q = (runWord h v hv x).1.top r →
        Odd (q : ℕ) ∧ (r : ℕ) = q + 1 := by
  intro t u v
  induction v generalizing t with
  | nil =>
    intro hv x _ hW htop
    cases hv
    have e : runWord h [] rfl x = x := runWord_nil h rfl x
    rw [e]
    exact ⟨hW, htop⟩
  | cons y v ih =>
    intro hv x hcups hW htop
    obtain ⟨rfl, hv'⟩ := hv
    have e : runWord h (y :: v) ⟨rfl, hv'⟩ x = runWord h v hv' (runSlice h y x) :=
      runWord_cons h y v _ x
    rw [e]
    obtain ⟨l, a, r, rfl, ha, hl⟩ := hcups y List.mem_cons_self
    refine ih hv' _ (fun z hz ↦ hcups z (List.mem_cons_of_mem _ hz)) (fun J ↦ ?_) ?_
    · show BeadCalculus.appendPiece k (cupTrunc D d w J a) (x.2 J) = _
      rw [cupTrunc, if_pos ha, hW J]
      exact appendPiece_one
    · intro q p hqp e
      have e' : (StrandTrace.addCup l r a x.1).top q = (StrandTrace.addCup l r a x.1).top p := e
      clear e ih hW hcups
      simp only [StrandTrace.addCup, StrandTrace.top] at e'
      rw [Nat.odd_iff] at hl ⊢
      by_cases hq : (q : ℕ) < l.length ∨ l.length + 2 ≤ (q : ℕ)
      · by_cases hp : (p : ℕ) < l.length ∨ l.length + 2 ≤ (p : ℕ)
        · rw [dif_pos hq, dif_pos hp] at e'
          obtain ⟨h₁, h₂⟩ := htop (beside l [a, a.flip] [] r q hq) (beside l [a, a.flip] [] r p hp)
            (by simp only [beside, List.length_nil, List.length_cons]; split_ifs <;> omega)
            (Fin.castSucc_inj.1 e')
          simp only [beside, List.length_nil, List.length_cons, Nat.odd_iff] at h₁ h₂
          split_ifs at h₁ h₂ <;> omega
        · rw [dif_pos hq, dif_neg hp] at e'
          exact absurd e' (Fin.castSucc_lt_last _).ne
      · by_cases hp : (p : ℕ) < l.length ∨ l.length + 2 ≤ (p : ℕ)
        · rw [dif_neg hq, dif_pos hp] at e'
          exact absurd e'.symm (Fin.castSucc_lt_last _).ne
        · omega

variable {h} {sd : Fin m → Bool} {V : RootPower D.a d m}

omit [Algebra ℚ k] [Fintype I] [DecidableEq I] in
/-- A stage whose words are renumbered. -/
theorem sigma_recount_eq {t : List (TangleEnd Unit)} {p p' : StrandTrace s t} (e : p' = p)
    (W : ℕ → BeadCalculus.Words k (Polynomial (Free I k)) p') :
    (⟨p, fun J ↦ BeadCalculus.recount k (congrArg Sigma.fst e) (W J)⟩ : CalculusStage I k s t) =
      ⟨p', W⟩ := by
  subst e
  exact Sigma.ext rfl (heq_of_eq (funext fun J ↦ recount_rfl _ _))

/-- A maximum run from right to left over the positions `p`, `q` makes one piece of their two. -/
theorem IsLineValue.cap {l r : List (TangleEnd Unit)} {a : TangleEnd Unit} (ha : a.2 = false)
    {x : CalculusStage I k s (l ++ ([a, a.flip] ++ r))}
    {P : Fin (l ++ ([a, a.flip] ++ r)).length → Fin m}
    {g : Fin m → Fin x.1.numPieces} {π : Fin x.1.numPieces ↪ Fin N}
    (hx : IsLineValue d h sd V P x g π) {p q : Fin m}
    (hp : P (middle l [a, a.flip] r ⟨0, by simp⟩) = p)
    (hq : P (middle l [a, a.flip] r ⟨1, by simp⟩) = q) (hne : g p ≠ g q)
    (hlt : ∀ u v, g u = g p → g v = g q → u < v)
    (P' : Fin (l ++ ([] ++ r)).length → Fin m)
    (hP' : ∀ (i : Fin (l ++ ([] ++ r)).length) (j : Fin (l ++ ([a, a.flip] ++ r)).length),
      (j : ℕ) = (if (i : ℕ) < l.length then (i : ℕ) else i + 2) → P' i = P j)
    {y : CalculusStage I k s (l ++ ([] ++ r))} (hy : runSlice h ⟨l, .cap a, r⟩ x = y) :
    ∃ (ψ : Fin x.1.numPieces → Fin y.1.numPieces)
      (π' : Fin y.1.numPieces ↪ Fin N),
      IsLineValue d h sd V P' y (ψ ∘ g) π' ∧
        y.1.bottom = ψ ∘ x.1.bottom ∧
        ∀ u v, ψ u = ψ v ↔ u = v ∨ (u = g p ∧ v = g q) ∨ (u = g q ∧ v = g p) := by
  obtain ⟨⟨_ | c, top, bottom⟩, W⟩ := x
  · exact (top (middle l [a, a.flip] r ⟨0, by simp⟩)).elim0
  obtain ⟨hW, htop, hdir⟩ := hx
  set i := top (middle l [a, a.flip] r ⟨0, by simp⟩) with hi
  set j := top (middle l [a, a.flip] r ⟨1, by simp⟩) with hj
  have hip : g p = i := by rw [← hp]; exact (htop _).symm
  have hjq : g q = j := by rw [← hq]; exact (htop _).symm
  rw [hip, hjq] at hne hlt
  have hne' : top (middle l [a, a.flip] r ⟨0, by simp⟩) ≠
      top (middle l [a, a.flip] r ⟨1, by simp⟩) := hne
  let kept : Fin (l ++ ([] ++ r)).length → Fin (c + 1) := fun z ↦
    top (beside l [] [a, a.flip] r z (by have := z.2; simp; omega))
  let p' : StrandTrace s (l ++ ([] ++ r)) :=
    ⟨c, fun z ↦ absorb i j hne (kept z), fun z ↦ absorb i j hne (bottom z)⟩
  have e : p' = StrandTrace.addCap l r a ⟨c + 1, top, bottom⟩ :=
    by simp only [StrandTrace.addCap]; rw [dif_neg hne']
  have e' : runSlice h ⟨l, .cap a, r⟩ ⟨⟨c + 1, top, bottom⟩, W⟩ =
      (⟨p', fun J ↦ BeadCalculus.joinPieces k i j hne false 1 (W J)⟩ :
        CalculusStage I k s (l ++ ([] ++ r))) := by
    refine Eq.trans ?_ (sigma_recount_eq e
      fun J ↦ BeadCalculus.joinPieces k i j hne false 1 (W J))
    refine Sigma.ext rfl (heq_of_eq (funext fun J ↦ ?_))
    simp only [runSlice, BeadCalculus.addSlice, BeadCalculus.addCap, capTrunc, ha,
      Bool.false_eq_true, if_false, dif_neg hne']
    rfl
  obtain rfl := e'.symm.trans hy
  refine ⟨absorb i j hne, (Fin.succAboveEmb j).trans π, ⟨hW.joinPieces i j hne hlt, fun z ↦ ?_,
    fun z ↦ ?_⟩, rfl, fun u v ↦ ?_⟩
  · exact congrArg (absorb i j hne) ((htop _).trans
      (congrArg g (hP' z _ (by
        simp only [beside, List.length_nil, List.length_cons]; split_ifs <;> omega)).symm))
  · rw [hP' z (beside l [] [a, a.flip] r z (by have := z.2; simp; omega))
      (by simp only [beside, List.length_nil, List.length_cons]; split_ifs <;> omega), ← hdir]
    simp only [Fin.getElem_fin, beside, List.getElem_append, List.length_cons, List.length_nil]
    split_ifs <;> grind
  · rw [hip, hjq, ← (Fin.succAbove_right_injective (p := j)).eq_iff,
      SlicedTangle.succAbove_absorb, SlicedTangle.succAbove_absorb]
    split_ifs <;> grind

private theorem length_bottomEnds (M : ℕ) : (bottomEnds M).length = M * 2 := by
  simp [List.length_flatten]

/-- Maxima over all the pairs, from the right, leave a piece for each pair or fewer. -/
theorem IsLineValue.caps {M : ℕ} {V : RootPower D.a d (M * 2)} {sd : Fin (M * 2) → Bool}
    (Φ : ∀ n', (Fin (M * 2) → Fin n') → (Fin s.length → Fin n') → Prop)
    (hΦψ : ∀ n' n'' (ψ : Fin n' → Fin n'') g b, Φ n' g b → Φ n'' (ψ ∘ g) (ψ ∘ b)) :
    ∀ (j : ℕ) (hj : j ≤ M) {t : List (TangleEnd Unit)} (ht : t = bottomEnds j)
      (hv : IsPath t (pairCaps (List.replicate j upEnd)) [])
      (x : CalculusStage I k s t) (g : Fin (M * 2) → Fin x.1.numPieces)
      (π : Fin x.1.numPieces ↪ Fin N),
      IsLineValue d h sd V
        (fun i ↦ Fin.castLE (Nat.mul_le_mul_right 2 hj)
          (Fin.cast ((congrArg List.length ht).trans (length_bottomEnds j)) i)) x g π →
      (∀ u v z : Fin (M * 2), u ≤ v → v ≤ z → g u = g z → g v = g u) →
      (∀ i : Fin M, (g ⟨(i : ℕ) * 2, by omega⟩ = g ⟨(i : ℕ) * 2 + 1, by omega⟩) ↔ j ≤ (i : ℕ)) →
      Φ _ g x.1.bottom →
      ∀ y, runWord h _ hv x = y →
      ∃ (g' : Fin (M * 2) → Fin y.1.numPieces) (π' : Fin y.1.numPieces ↪ Fin N),
        HasPieceValue h sd g' π' V y.2 ∧
          (∀ i : Fin M, g' ⟨(i : ℕ) * 2, by omega⟩ = g' ⟨(i : ℕ) * 2 + 1, by omega⟩) ∧
          Φ _ g' y.1.bottom
  | 0, hj, t, ht, hv, x, g, π, hx, hconv, hpair, hΦ, y, hy => by
    subst ht
    have e : runWord h (pairCaps (List.replicate 0 upEnd)) hv x = x := runWord_nil h hv x
    obtain rfl := e.symm.trans hy
    exact ⟨g, π, hx.1, fun i ↦ (hpair i).2 i.val.zero_le, hΦ⟩
  | j + 1, hj, t, ht, hv, x, g, π, hx, hconv, hpair, hΦ, y, hy => by
    have hbe : bottomEnds (j + 1) = bottomEnds j ++ ([downEnd, downEnd.flip] ++ []) := by
      simp [bottomEnds, List.replicate_succ', TangleEnd.flip]
    have hw : pairCaps (List.replicate (j + 1) upEnd) =
        ⟨bottomEnds j, .cap downEnd, []⟩ :: pairCaps (List.replicate j upEnd) := by
      rw [List.replicate_succ', pairCaps_append, pairEnds_replicate_upEnd]
      simp [pairCaps, Slice.whisker, TangleEnd.flip]
    obtain rfl : t = bottomEnds j ++ ([downEnd, downEnd.flip] ++ []) := ht.trans hbe
    revert hv hy
    rw [hw]
    intro hv hy
    have hv' := hv.2
    have e : runWord h (⟨bottomEnds j, .cap downEnd, []⟩ :: pairCaps (List.replicate j upEnd))
        hv x = runWord h _ hv' (runSlice h ⟨bottomEnds j, .cap downEnd, []⟩ x) :=
      runWord_cons h ⟨bottomEnds j, .cap downEnd, []⟩ _ _ x
    obtain rfl := e.symm.trans hy
    set p : Fin (M * 2) := ⟨j * 2, by omega⟩ with hp
    set q : Fin (M * 2) := ⟨j * 2 + 1, by omega⟩ with hq
    have hne : g p ≠ g q := fun e ↦ by
      have := (hpair ⟨j, by omega⟩).1 e
      simp at this
    have hlt : ∀ u v, g u = g p → g v = g q → u < v := fun u v hu hv₂ ↦ by
      by_contra hle
      rw [not_lt] at hle
      rcases le_or_gt u q with h₁ | h₁
      · exact hne (hu.symm.trans ((hconv v u q hle h₁ hv₂).trans hv₂))
      · exact hne (hconv p q u (by simp [hp, hq, Fin.le_def]) h₁.le hu.symm).symm
    obtain ⟨ψ, π', hx', hbot, hker⟩ := hx.cap (p := p) (q := q) rfl
      (by ext; simp [middle, hp]) (by ext; simp [middle, hq])
      hne hlt (fun i ↦ Fin.castLE (Nat.mul_le_mul_right 2 (by omega : j ≤ M))
        (Fin.cast (by simp [List.length_flatten]) i)) (fun i z hz ↦ by
          ext
          have := i.2
          simp [List.length_flatten] at this hz ⊢
          rw [if_pos this] at hz
          exact hz.symm) rfl
    refine IsLineValue.caps Φ hΦψ j (by omega) (by simp [Slice.tgt, Generator.tgt]) hv' _
      (ψ ∘ g) π' hx' ?_ ?_
      (hbot ▸ hΦψ _ _ ψ g _ hΦ) _ rfl
    · intro u v z huv hvz e
      rcases (hker _ _).1 e with e | ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
      · exact congrArg ψ (hconv u v z huv hvz e)
      · refine (hker _ _).2 ?_
        rcases le_or_gt v p with h₁ | h₁
        · exact Or.inl (hconv u v p huv h₁ e₁)
        · have h₂ : q ≤ v := by simp [hp, hq, Fin.le_def, Fin.lt_def] at h₁ ⊢; omega
          exact Or.inr (Or.inr ⟨(hconv q v z h₂ hvz e₂.symm).trans rfl, e₁⟩)
      · exact absurd (hlt z u e₂ e₁) (huv.trans hvz).not_gt
    · intro i
      constructor
      · intro e
        by_contra hlt'
        rcases (hker _ _).1 e with e | ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
        · exact absurd ((hpair i).1 e) (by omega)
        · exact hne (e₂.symm.trans (hconv ⟨(i : ℕ) * 2, by omega⟩ ⟨(i : ℕ) * 2 + 1, by omega⟩ p
            (by simp [Fin.le_def]) (by simp [hp, Fin.le_def]; omega) e₁) |>.trans e₁).symm
        · exact absurd (hlt _ _ e₂ e₁) (by simp [Fin.lt_def])
      · intro hi
        rcases eq_or_lt_of_le hi with hi | hi
        · exact (hker _ _).2 (Or.inr (Or.inl ⟨congrArg g (Fin.ext (by simp [hp, hi])),
            congrArg g (Fin.ext (by simp [hq, hi]))⟩))
        · exact congrArg ψ ((hpair i).2 hi)

/-- A value of the calculus on the whole word of a bottom tangle gives its invariant. -/
theorem rootPlace_invariant_eq_pieceValue (T : BottomTangleDiagram n)
    {g : Fin m → Fin T.diagram.strandTrace.numPieces}
    {π : Fin T.diagram.strandTrace.numPieces ↪ Fin N}
    (hW : HasPieceValue h sd g π V fun J ↦ BeadCalculus.decorate (legTrunc d J)
      (crossingTrunc D d w h J) (cupTrunc D d w J) (capTrunc D d w J) T.diagram) :
    rootPlace D.a d ((Equiv.ofBijective _ T.bijective_component).toEmbedding.trans π)
        (rootUniversalInvariant D d w h T) = pieceValue h sd g π V := by
  refine sub_eq_zero.1 (rootPower_eq_zero _ fun J ↦ ?_)
  obtain ⟨y, hy⟩ := mem_powerMultiples.1
    (add_mem (rootPlace_invariant_sub_mem D h T J π) (hW J))
  rw [sub_add_sub_cancel] at hy
  exact ⟨(X : PowerSeries k) ^ J • y, by rw [smul_smul, ← pow_add, ← two_mul, hy]⟩

/-- The universal invariant of a serpentine bottom tangle is the block product of the caps of the
pairs of the value of its braid. -/
theorem rootUniversalInvariant_serpentine (h : IsStandardData D d w) (l : Fin n → ℕ)
    (P : BraidWord (2 * ∑ i, (l i + 1)))
    (hP : BraidGroup.ofWord P ∈ BraidGroup.pureBraidGroup _) :
    rootUniversalInvariant D d w h (BottomTangleDiagram.serpentine l P hP) =
      blockMerge D.a d (BottomTangleDiagram.blockIndex l) (capPairs h
        ↑(braidValue h (BraidGroup.ofWord (n := (∑ i, (l i + 1)) * 2)
          (P.map (Prod.map (Fin.cast (congrArg (· - 1) (mul_comm 2 (∑ i, (l i + 1)))))
            _root_.id))))) := by
  set Q : BraidWord ((∑ i, (l i + 1)) * 2) := P.map (Prod.map (Fin.cast _) _root_.id)
  obtain ⟨hQe, hQs⟩ := braidSlices_cast (congrArg (· - 1) (mul_comm 2 (∑ i, (l i + 1))))
    (bottomEnds (∑ i, (l i + 1))) P
  obtain ⟨T, hT⟩ : ∃ T, T = BottomTangleDiagram.serpentine l P hP := ⟨_, rfl⟩
  rw [← hT]
  have hcups : IsPath (bottomEnds n) (serpentineCups (fun _ : Fin n => ()) l)
      (bottomEnds (∑ i, (l i + 1))) := by
    have := isPath_serpentineCups (fun _ : Fin n => ()) l
    rwa [pairEnds_unit, serpentineLine_unit] at this
  have hends : braidEnds (bottomEnds (∑ i, (l i + 1))) Q = bottomEnds (∑ i, (l i + 1)) :=
    hQe.trans (braidEnds_of_pure (by rw [length_bottomEnds, mul_comm]) hP)
  have hcaps : IsPath (bottomEnds (∑ i, (l i + 1)))
      (pairCaps (List.replicate (∑ i, (l i + 1)) upEnd)) [] := by
    have := isPath_serpentineCaps (fun _ : Fin n => ()) l
    rwa [serpentineLine_unit, serpentineCaps_unit] at this
  let x₀ : CalculusStage I k (bottomEnds n) (bottomEnds n) :=
    ⟨StrandTrace.initial (bottomEnds n), fun _ ↦ PiTensorProduct.tprod k fun _ ↦ 1⟩
  set x₁ := runWord h _ hcups x₀ with hx₁
  obtain ⟨hW₁, htop₁⟩ := runWord_cups h _ hcups x₀ (forall_serpentineCups _ _) (fun _ ↦ rfl)
    fun q r hqr e ↦ absurd (congrArg Fin.val e) hqr.ne
  obtain ⟨f, C, htr, hbot, -⟩ := exists_traces_pieces hcups x₀.1 _root_.id
  obtain ⟨-, htrace⟩ := traces_serpentineCups l htr (by simp [List.length_flatten, mul_comm])
  set sd : Fin ((∑ i, (l i + 1)) * 2) → Bool := fun p ↦ decide ((p : ℕ) % 2 = 1) with hsd
  let g₁ : Fin ((∑ i, (l i + 1)) * 2) → Fin x₁.1.numPieces := fun p ↦
    x₁.1.top (Fin.cast (length_bottomEnds (∑ i, (l i + 1))).symm p)
  let π₁ : Fin x₁.1.numPieces ↪ Fin (x₁.1.numPieces + 2) := Fin.castLEEmb (by omega)
  let Φ : ∀ n', (Fin ((∑ i, (l i + 1)) * 2) → Fin n') →
      (Fin (bottomEnds n).length → Fin n') → Prop :=
    fun n' g b ↦ (∀ (i : Fin n) (j : Fin (l i + 1)) (u v : Fin ((∑ i, (l i + 1)) * 2)),
      (u : ℕ) = 2 * (finSigmaFinEquiv (n := fun i => l i + 1) ⟨i, j⟩ : ℕ) + 1 →
      (v : ℕ) = 2 * (finSigmaFinEquiv (n := fun i => l i + 1) ⟨i, j⟩ : ℕ) + 2 →
      (j : ℕ) < l i → g u = g v) ∧
    ∀ (i : Fin n) (j : Fin (l i + 1)) (u : Fin ((∑ i, (l i + 1)) * 2))
        (z : Fin (bottomEnds n).length),
      (u : ℕ) = 2 * (finSigmaFinEquiv (n := fun i => l i + 1) ⟨i, j⟩ : ℕ) + 1 →
      (z : ℕ) = 2 * (i : ℕ) + 1 → ¬ (j : ℕ) < l i → g u = b z
  have hΦψ : ∀ n' n'' (ψ : Fin n' → Fin n'') g b, Φ n' g b → Φ n'' (ψ ∘ g) (ψ ∘ b) :=
    fun _ _ ψ g b hg ↦ ⟨fun i j u v hu hv hj ↦ congrArg ψ (hg.1 i j u v hu hv hj),
      fun i j u z hu hz hj ↦ congrArg ψ (hg.2 i j u z hu hz hj)⟩
  have hT₁ : ∀ (u : Fin ((∑ i, (l i + 1)) * 2)),
      (List.ofFn fun j ↦ x₁.1.top j)[(u : ℕ)]? = some (g₁ u) := fun u ↦ by
    rw [List.getElem?_eq_getElem (by simp), List.getElem_ofFn]
    rfl
  have hΦ₁ : Φ _ g₁ x₁.1.bottom := by
    refine ⟨fun i j u v hu hv hj ↦ ?_, fun i j u z hu hz hj ↦ ?_⟩
    · have := htrace i j
      rw [if_pos hj, ← hu, ← hv] at this
      exact Option.some.inj ((hT₁ u).symm.trans (this.trans (hT₁ v)))
    · have := htrace i j
      rw [if_neg hj, ← hu, ← hz] at this
      have hS : (List.ofFn fun j ↦ f (x₀.1.top j))[(z : ℕ)]? = some (x₁.1.bottom z) := by
        rw [List.getElem?_eq_getElem (by simp only [List.length_ofFn]; exact z.2),
          List.getElem_ofFn]
        exact congrArg some (hbot z).symm
      exact Option.some.inj ((hT₁ u).symm.trans (this.trans hS))
  have hg₁ : IsExtremal sd g₁ := fun p q e ↦ by
    rcases lt_trichotomy (p : ℕ) q with hpq | hpq | hpq
    · obtain ⟨h₁, h₂⟩ := htop₁ (Fin.cast (length_bottomEnds (∑ i, (l i + 1))).symm p)
        (Fin.cast (length_bottomEnds (∑ i, (l i + 1))).symm q) hpq e.symm
      rw [if_pos (show sd p = true from decide_eq_true (Nat.odd_iff.1 h₁))]
      exact Fin.le_def.2 hpq.le
    · obtain rfl := Fin.ext hpq
      split_ifs <;> exact le_rfl
    · obtain ⟨h₁, h₂⟩ := htop₁ (Fin.cast (length_bottomEnds (∑ i, (l i + 1))).symm q)
        (Fin.cast (length_bottomEnds (∑ i, (l i + 1))).symm p) hpq e
      simp only [Fin.val_cast, Nat.odd_iff] at h₁ h₂
      rw [if_neg (show ¬sd p = true from fun e ↦ by simp [hsd] at e; omega)]
      exact Fin.le_def.2 hpq.le
  have hline₁ : IsLineValue d h sd (1 : RootPower D.a d ((∑ i, (l i + 1)) * 2))
      (Fin.cast (length_bottomEnds (∑ i, (l i + 1)))) x₁ g₁ π₁ := by
    refine ⟨fun J ↦ ?_, fun i ↦ rfl, fun i ↦ ?_⟩
    · rw [pieceValue_one, hW₁ J, placeWords_tprod]
      have e : Function.extend π₁ (fun _ ↦ letters (1 : TensorAlgebra k (Polynomial (Free I k))))
          1 =
          1 := funext fun z ↦ by
        by_cases hz : ∃ u, π₁ u = z
        · obtain ⟨u, rfl⟩ := hz
          simp [π₁.injective.extend_apply]
        · rw [Function.extend_apply' _ _ _ hz]
      rw [e, ← PiTensorProduct.one_def, map_one, sub_self]
      exact zero_mem _
    · have key : ∀ (L i : ℕ) (hi : i < (bottomEnds L).length),
          ((bottomEnds L)[i]).2 = decide (i % 2 = 1) := by
        intro L
        induction L with
        | zero => simp
        | succ L ih =>
          intro i hi
          rcases i with _ | _ | i
          · simp [bottomEnds, List.replicate_succ]
          · simp [bottomEnds, List.replicate_succ]
          · simp only [bottomEnds, List.replicate_succ, List.flatten_cons, List.cons_append,
              List.nil_append, List.getElem_cons_succ, show (i + 2) % 2 = i % 2 by omega]
            exact ih i _
      exact key _ i i.2
  obtain ⟨g₂, π₂, hx₂, hg₂, -, hΦ₂, hcon₂⟩ := hline₁.braid
    (fun n' g b ↦ Φ n' g b ∧ ∀ u v : Fin ((∑ i, (l i + 1)) * 2), (u : ℕ) < v → g u = g v →
      Odd (u : ℕ) ∧ (v : ℕ) = u + 1)
    (length_bottomEnds (∑ i, (l i + 1))) Q (isPath_braidSlices _ _) x₁ g₁ π₁ hg₁ le_rfl
    ⟨hΦ₁, fun u v huv e ↦ htop₁ (Fin.cast (length_bottomEnds (∑ i, (l i + 1))).symm u)
      (Fin.cast (length_bottomEnds (∑ i, (l i + 1))).symm v) huv e⟩
  revert hx₂ hg₂ hΦ₂ hcon₂ g₂ π₂
  have hτ : BraidGroup.toPerm (BraidGroup.ofWord Q) = 1 :=
    BraidGroup.toPerm_ofWord_cast (mul_comm 2 (∑ i, (l i + 1))) P hP
  rw [hτ]
  have hcaps' : IsPath (braidEnds (bottomEnds (∑ i, (l i + 1))) Q)
      (pairCaps (List.replicate (∑ i, (l i + 1)) upEnd)) [] := hends.symm ▸ hcaps
  set hb := isPath_braidSlices (Coupon := NoCoupon Unit) (bottomEnds (∑ i, (l i + 1))) Q
  intro g₂ π₂ hx₂ hg₂ hΦ₂ hcon₂
  rw [one_mul] at hx₂
  obtain ⟨g₃, π₃, hW₃, hpair₃, hΦ₃⟩ := IsLineValue.caps (s := bottomEnds n) Φ hΦψ
    (∑ i, (l i + 1)) le_rfl hends hcaps'
    (runWord h _ hb x₁) g₂ π₂
    (by convert hx₂ using 2; ext; simp)
    (fun u v z huv hvz e ↦ by
      rcases eq_or_lt_of_le (huv.trans hvz) with huz | huz
      · rw [le_antisymm huv (hvz.trans huz.ge)]
      · obtain ⟨-, hz⟩ := hcon₂ u z huz e
        rcases eq_or_lt_of_le huv with huv | huv
        · rw [huv]
        · rw [show v = z from Fin.ext (by omega), e])
    (fun i ↦ ⟨fun e ↦ by
        obtain ⟨h₁, -⟩ := hcon₂ _ _ (show (i : ℕ) * 2 < (i : ℕ) * 2 + 1 by omega) e
        simp [Nat.odd_iff] at h₁,
      fun hi ↦ absurd hi (by omega)⟩) hΦ₂ _ rfl
  have hfull : ∀ v (hv : IsPath (bottomEnds n) v []),
      v = serpentineCups (fun _ : Fin n => ()) l ++
        (braidSlices (bottomEnds (∑ i, (l i + 1))) Q ++
          pairCaps (List.replicate (∑ i, (l i + 1)) upEnd)) →
      runWord h v hv x₀ = runWord h _ hcaps' (runWord h _ hb x₁) := by
    rintro v hv rfl
    rw [runWord_append h _ _ hcups (hb.append hcaps') hv, runWord_append h _ _ hb hcaps']
  have hrun := hfull T.diagram.slices T.diagram.isPath (by
    rw [hT, BottomTangleDiagram.slices_serpentine, hQs])
  revert hW₃ hpair₃ hΦ₃ g₃ π₃
  rw [← hrun]
  intro g₃ π₃ hW₃ hpair₃ hΦ₃
  set σ := Equiv.ofBijective _ T.bijective_component with hσ
  have hg₃ : ∀ p, g₃ p = σ (BottomTangleDiagram.blockIndex l ⟨(p : ℕ) / 2, by omega⟩) := by
    have hlast : ∀ (i : Fin n) (e : ℕ) (j : Fin (l i + 1)), (j : ℕ) + e = l i →
        ∀ u : Fin ((∑ i, (l i + 1)) * 2),
          (u : ℕ) = 2 * (finSigmaFinEquiv (n := fun i => l i + 1) ⟨i, j⟩ : ℕ) + 1 →
          g₃ u = σ i := by
      intro i e
      induction e with
      | zero =>
        intro j hj u hu
        exact hΦ₃.2 i j u ⟨2 * (i : ℕ) + 1, by simp [List.length_flatten]; omega⟩ hu rfl (by omega)
      | succ e ih =>
        intro j hj u hu
        obtain ⟨j', hj'⟩ : ∃ j' : Fin (l i + 1), (j' : ℕ) = j + 1 := ⟨⟨j + 1, by omega⟩, rfl⟩
        have hpos : (finSigmaFinEquiv (n := fun i => l i + 1) ⟨i, j'⟩ : ℕ) =
            (finSigmaFinEquiv (n := fun i => l i + 1) ⟨i, j⟩ : ℕ) + 1 := by
          simp [finSigmaFinEquiv_apply, hj']
          omega
        have hlt := (finSigmaFinEquiv (n := fun i => l i + 1) ⟨i, j'⟩).2
        set c : ℕ := (finSigmaFinEquiv (n := fun i => l i + 1) ⟨i, j⟩ : ℕ)
        rw [hΦ₃.1 i j u ⟨(c + 1) * 2, by omega⟩ hu (by show (c + 1) * 2 = _; omega) (by omega),
          hpair₃ ⟨c + 1, by omega⟩, ih j' (by omega) _ (by show (c + 1) * 2 + 1 = _; omega)]
    intro p
    obtain ⟨⟨i, j⟩, hij⟩ :=
      (finSigmaFinEquiv (n := fun i => l i + 1)).surjective ⟨(p : ℕ) / 2, by omega⟩
    have hv : (finSigmaFinEquiv (n := fun i => l i + 1) ⟨i, j⟩ : ℕ) = (p : ℕ) / 2 :=
      congrArg Fin.val hij
    rw [show BottomTangleDiagram.blockIndex l ⟨(p : ℕ) / 2, by omega⟩ = i by
      simp [BottomTangleDiagram.blockIndex, ← hij]]
    rcases Nat.mod_two_eq_zero_or_one (p : ℕ) with h2 | h2
    · rw [show p = ⟨(p : ℕ) / 2 * 2, by omega⟩ from Fin.ext (by simp; omega),
        hpair₃ ⟨(p : ℕ) / 2, by omega⟩]
      exact hlast i (l i - j) j (by omega) _ (by simp [hv]; omega)
    · exact hlast i (l i - j) j (by omega) p (by omega)
  have hsub : rootPlace D.a d (σ.toEmbedding.trans π₃) (rootUniversalInvariant D d w h T) =
      pieceValue h sd g₃ π₃ ↑(braidValue h (BraidGroup.ofWord Q)) :=
    rootPlace_invariant_eq_pieceValue T hW₃
  have hval := hsub.trans (pieceValue_pairs (h := h) (BottomTangleDiagram.blockIndex l) σ π₃ hg₃
    (↑(braidValue h (BraidGroup.ofWord Q)) : RootPower D.a d ((∑ i, (l i + 1)) * 2)))
  exact (rootProject_rootPlace _ _).symm.trans
    ((congrArg (rootProject D.a d (σ.toEmbedding.trans π₃)) hval).trans
      (rootProject_rootPlace _ _))

end FormalQuantumGroup

end Canon

end
