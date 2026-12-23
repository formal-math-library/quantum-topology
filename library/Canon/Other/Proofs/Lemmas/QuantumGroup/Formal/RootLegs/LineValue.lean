import Canon.Other.Proofs.Lemmas.Knot.Tangle.BraidSlices
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootLegs.Braiding
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootLegs.FibreValue

/-!
# The bead calculus along the crossings of a braid

A stage of the bead calculus is the set of pieces below a line with the truncated values on them.
If the value at a stage is that of an element on the positions of the line, then after the
crossings of a braid word it is that of the element times the value of the braid.

## Main definitions

* `Canon.FormalQuantumGroup.CalculusStage`, `Canon.FormalQuantumGroup.runWord`: stages of the
  calculus and the calculus along a word.
* `Canon.FormalQuantumGroup.IsLineValue`: the value at a stage is that of an element on the
  positions of the line.

## Main statements

* `Canon.FormalQuantumGroup.IsLineValue.braid`: the crossings of a braid.
-/

open scoped TensorProduct
open PowerSeries Canon.LegMerge

noncomputable section

namespace Canon.FormalQuantumGroup

open SlicedTangle SlicedTangle.StrandTrace

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [CommRing k] [Algebra ℚ k]
  {D : CartanDatum I} {d : I → kˣ} {w : List I} (h : IsStandardData D d w) {m n N : ℕ}
  {s t : List (TangleEnd Unit)}

variable (k I) in
/-- The pieces below a line with the truncated values of the calculus on them. -/
abbrev CalculusStage (s t : List (TangleEnd Unit)) : Type _ :=
  Σ p : StrandTrace s t, ℕ → BeadCalculus.Words k (Polynomial (Free I k)) p

/-- The calculus along a word. -/
def runWord {t u : List (TangleEnd Unit)} (v : List (Slice Unit (NoCoupon Unit)))
    (hv : IsPath t v u) (x : CalculusStage I k s t) : CalculusStage I k s u :=
  ⟨x.1.addWord v hv, fun J ↦ BeadCalculus.addWord (legTrunc d J) (crossingTrunc D d w h J)
    (cupTrunc D d w J) (capTrunc D d w J) v hv x.1 (x.2 J)⟩

/-- The calculus along one slice. -/
def runSlice (y : Slice Unit (NoCoupon Unit)) (x : CalculusStage I k s y.src) :
    CalculusStage I k s y.tgt :=
  ⟨StrandTrace.addSlice y x.1, fun J ↦ BeadCalculus.addSlice (legTrunc d J)
    (crossingTrunc D d w h J) (cupTrunc D d w J) (capTrunc D d w J) y x.1 (x.2 J)⟩

omit [Algebra ℚ k] in
theorem recount_rfl {A : Type*} [Ring A] [Algebra k A] {n : ℕ} (e : n = n)
    (z : ⨂[k] _ : Fin n, TensorAlgebra k A) : BeadCalculus.recount k e z = z := by
  simp [BeadCalculus.recount, PiTensorProduct.reindex_refl]

theorem runWord_nil (hv : IsPath t [] t) (x : CalculusStage I k s t) :
    runWord h [] hv x = x := by
  obtain ⟨p, W⟩ := x
  refine Sigma.ext rfl (heq_of_eq (funext fun J ↦ ?_))
  simp only [runWord, BeadCalculus.addWord]
  exact recount_rfl _ _

theorem runWord_cons {u : List (TangleEnd Unit)} (y : Slice Unit (NoCoupon Unit))
    (v : List (Slice Unit (NoCoupon Unit))) (hv : IsPath y.src (y :: v) u)
    (x : CalculusStage I k s y.src) :
    runWord h (y :: v) hv x = runWord h v hv.2 (runSlice h y x) := by
  obtain ⟨p, W⟩ := x
  refine Sigma.ext rfl (heq_of_eq (funext fun J ↦ ?_))
  exact congrArg (fun z ↦ BeadCalculus.addWord (legTrunc d J) (crossingTrunc D d w h J)
    (cupTrunc D d w J) (capTrunc D d w J) v hv.2 (StrandTrace.addSlice y p)
    (BeadCalculus.addSlice (legTrunc d J) (crossingTrunc D d w h J) (cupTrunc D d w J)
      (capTrunc D d w J) y p z)) (recount_rfl _ (W J))

theorem runWord_append : ∀ {t u u' : List (TangleEnd Unit)}
    (v v' : List (Slice Unit (NoCoupon Unit))) (hv : IsPath t v u) (hv' : IsPath u v' u')
    (hvv : IsPath t (v ++ v') u') (x : CalculusStage I k s t),
    runWord h (v ++ v') hvv x = runWord h v' hv' (runWord h v hv x) := by
  intro t u u' v
  induction v generalizing t with
  | nil =>
    intro v' hv hv' hvv x
    cases hv
    exact (congrArg (runWord h v' hv') (runWord_nil h rfl x)).symm
  | cons y v ih =>
    intro v' hv hv' hvv x
    obtain ⟨hy, hv⟩ := hv
    subst hy
    exact (runWord_cons h y (v ++ v') hvv x).trans ((ih v' hv hv' hvv.2 _).trans
      (congrArg (runWord h v' hv') (runWord_cons h y v ⟨rfl, hv⟩ x).symm))

theorem runWord_singleton (y : Slice Unit (NoCoupon Unit)) (hv : IsPath y.src [y] y.tgt)
    (x : CalculusStage I k s y.src) : runWord h [y] hv x = runSlice h y x :=
  (runWord_cons h y [] hv x).trans (runWord_nil h hv.2 _)

variable (d) in
/-- The value of the calculus at a stage is that of `V` on the positions which `P` gives to the
points of the line, `g` saying on which piece a position lies. -/
def IsLineValue (sd : Fin m → Bool) (V : RootPower D.a d m) (P : Fin t.length → Fin m)
    (x : CalculusStage I k s t) (g : Fin m → Fin x.1.numPieces)
    (π : Fin x.1.numPieces ↪ Fin N) : Prop :=
  HasPieceValue h sd g π V x.2 ∧ (∀ i, x.1.top i = g (P i)) ∧ ∀ i : Fin t.length, t[i].2 = sd (P i)

variable {h} {sd : Fin m → Bool} {V : RootPower D.a d m}

/-- A crossing multiplies the element on the positions on the right by its bead. -/
theorem IsLineValue.crossing {l r : List (TangleEnd Unit)} {a b : TangleEnd Unit} {o : Bool}
    {x : CalculusStage I k s (l ++ ([a, b] ++ r))} {P : Fin (l ++ ([a, b] ++ r)).length → Fin m}
    {g : Fin m → Fin x.1.numPieces} {π : Fin x.1.numPieces ↪ Fin N}
    (hx : IsLineValue d h sd V P x g π) (hg : IsExtremal sd g) (hN : x.1.numPieces + 2 ≤ N)
    {p q : Fin m} (hp : P (middle l [a, b] r ⟨0, by simp⟩) = p)
    (hq : P (middle l [a, b] r ⟨1, by simp⟩) = q) (hpq : p ≠ q)
    (P' : Fin (l ++ ([b, a] ++ r)).length → Fin m)
    (hP' : ∀ i, P' i = if (i : ℕ) = l.length then q else if (i : ℕ) = l.length + 1 then p
      else P ⟨i, by simpa using i.2⟩) :
    IsLineValue d h sd
      (V * ↑(if o then legBead h q p else (legBead h p q)⁻¹ : (RootPower D.a d m)ˣ)) P'
      (runSlice h ⟨l, .crossing a b o, r⟩ x) g π := by
  obtain ⟨hW, htop, hdir⟩ := hx
  have hpa : sd p = a.2 := by
    rw [← hp, ← hdir]
    simp [middle]
  have hqb : sd q = b.2 := by
    rw [← hq, ← hdir]
    simp [middle]
  refine ⟨?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨f, hf⟩ := exists_spareLegs (Finset.univ.image π) (r := 2)
      (by rw [Finset.card_image_of_injective _ π.injective]; simpa using hN)
    have hc : ∀ l' z, π z ≠ f l' := fun l' z e ↦
      hf l' (e ▸ Finset.mem_image_of_mem π (Finset.mem_univ z))
    have hcc : f 0 ≠ f 1 := f.injective.ne (by decide)
    have gp : g p = x.1.top (middle l [a, b] r ⟨0, by simp⟩) := by rw [htop, hp]
    have gq : g q = x.1.top (middle l [a, b] r ⟨1, by simp⟩) := by rw [htop, hq]
    cases o
    · have h' := hW.putLegs hg hpq (hc 0) (hc 1) hcc (rMatrixInvSeries D d w h)
      rw [gp, gq, hpa, hqb] at h'
      simp only [Bool.false_eq_true, if_false, legBead, dif_neg hpq, ← map_inv, Units.coe_map]
      erw [coe_rootRMatrix_inv]
      exact h'
    · have h' := hW.putLegs hg hpq.symm (hc 0) (hc 1) hcc (rMatrixSeries D d w h)
      rw [gp, gq, hpa, hqb] at h'
      simp only [if_true, coe_legBead_of_ne h hpq.symm, coe_rootRMatrix]
      exact h'
  · show (StrandTrace.addCrossing l r a b x.1).top i = _
    simp only [StrandTrace.addCrossing, StrandTrace.top, hP']
    split_ifs
    · exact (htop _).trans (congrArg g hq)
    · exact (htop _).trans (congrArg g hp)
    · exact htop _
  · rw [hP']
    split_ifs with h₁ h₂
    · rw [hqb]
      show (l ++ ([b, a] ++ r))[(i : ℕ)].2 = _
      simp [h₁]
    · rw [hpa]
      show (l ++ ([b, a] ++ r))[(i : ℕ)].2 = _
      simp [h₂]
    · rw [← hdir]
      show (l ++ ([b, a] ++ r))[(i : ℕ)].2 = (l ++ ([a, b] ++ r))[(i : ℕ)].2
      simp only [List.getElem_append, List.length_cons, List.length_nil]
      split_ifs <;> grind

theorem length_braidEnds_of_length (s' : List (TangleEnd Unit)) (Q : BraidWord m)
    (hs : s'.length = m) : (braidEnds s' Q).length = m := by simp [hs]

/-- The crossing at a place inside a line. -/
theorem exists_crossingAt : ∀ (u : List (TangleEnd Unit)) (i : ℕ) (o : Bool), i + 1 < u.length →
    ∃ l a b r, l.length = i ∧ u = l ++ ([a, b] ++ r) ∧ swapAt u i = l ++ ([b, a] ++ r) ∧
      crossingAt (Coupon := NoCoupon Unit) u i o = [⟨l, .crossing a b o, r⟩]
  | [], i, o, h => by simp at h
  | [_], i, o, h => by simp at h
  | a :: b :: r, 0, o, _ => ⟨[], a, b, r, rfl, rfl, rfl, rfl⟩
  | a :: b :: r, i + 1, o, h => by
    obtain ⟨l, x, y, r', hl, ht, hs, hc⟩ := exists_crossingAt (b :: r) i o (by simpa using h)
    exact ⟨a :: l, x, y, r', by simp [hl], by simp [ht], by simp [swapAt, hs],
      by simp [crossingAt, hc, Slice.whisker]⟩

/-- The crossing at a place of a line multiplies by the bead of its two positions. -/
theorem IsLineValue.crossingAt {u : List (TangleEnd Unit)} {i : ℕ} {o : Bool}
    (hi : i + 1 < u.length) (hv : IsPath u (crossingAt u i o) (swapAt u i))
    {x : CalculusStage I k s u} {P : Fin u.length → Fin m} (hinj : Function.Injective P)
    {g : Fin m → Fin x.1.numPieces} {π : Fin x.1.numPieces ↪ Fin N}
    (hx : IsLineValue d h sd V P x g π) (hg : IsExtremal sd g) (hN : x.1.numPieces + 2 ≤ N)
    (P' : Fin (swapAt u i).length → Fin m)
    (hP' : ∀ (j : Fin (swapAt u i).length) (j' : Fin u.length),
      (j' : ℕ) = Equiv.swap i (i + 1) (j : ℕ) → P' j = P j')
    (Φ : ∀ n', (Fin m → Fin n') → (Fin s.length → Fin n') → Prop) (hΦ : Φ _ g x.1.bottom) :
    ∃ (g' : Fin m → Fin (runWord h _ hv x).1.numPieces)
      (π' : Fin (runWord h _ hv x).1.numPieces ↪ Fin N),
      IsLineValue d h sd (V * ↑(if o then legBead h (P ⟨i + 1, hi⟩) (P ⟨i, by omega⟩)
          else (legBead h (P ⟨i, by omega⟩) (P ⟨i + 1, hi⟩))⁻¹ : (RootPower D.a d m)ˣ)) P'
          (runWord h _ hv x) g' π' ∧
        IsExtremal sd g' ∧ (runWord h _ hv x).1.numPieces + 2 ≤ N ∧
          Φ _ g' (runWord h _ hv x).1.bottom := by
  obtain ⟨l, a, b, r, rfl, rfl, hs, hc⟩ := exists_crossingAt u i o hi
  revert hv P' hP'
  rw [hs, hc]
  intro hv P' hP'
  have e : runWord h [⟨l, .crossing a b o, r⟩] hv x = runSlice h ⟨l, .crossing a b o, r⟩ x :=
    runWord_singleton h ⟨l, .crossing a b o, r⟩ hv x
  rw [e]
  exact ⟨g, π, hx.crossing hg hN rfl rfl (hinj.ne (by simp [middle, Fin.ext_iff])) P' fun j ↦ by
    split_ifs with h₁ h₂
    · exact hP' j _ (by simp [middle, h₁])
    · exact hP' j _ (by simp [middle, h₂])
    · exact hP' j _ (by simp [Equiv.swap_apply_of_ne_of_ne h₁ h₂]), hg, hN, hΦ⟩

/-- The crossings of a braid multiply the element on the positions by its value. -/
theorem IsLineValue.braid (Φ : ∀ n', (Fin m → Fin n') → (Fin s.length → Fin n') → Prop)
    {u : List (TangleEnd Unit)} (hu : u.length = m) :
    ∀ (Q : BraidWord m) (hv : IsPath u (braidSlices u Q) (braidEnds u Q))
      (x : CalculusStage I k s u) (g : Fin m → Fin x.1.numPieces)
      (π : Fin x.1.numPieces ↪ Fin N),
      IsLineValue d h sd V (Fin.cast hu) x g π → IsExtremal sd g → x.1.numPieces + 2 ≤ N →
      Φ _ g x.1.bottom →
      ∃ (g' : Fin m → Fin (runWord h _ hv x).1.numPieces)
        (π' : Fin (runWord h _ hv x).1.numPieces ↪ Fin N),
        IsLineValue d h sd (V * ↑(braidValue h (BraidGroup.ofWord Q)))
            (fun i ↦ (BraidGroup.toPerm (BraidGroup.ofWord Q))⁻¹
              (Fin.cast (length_braidEnds_of_length u Q hu) i))
            (runWord h _ hv x) g' π' ∧
          IsExtremal sd g' ∧ (runWord h _ hv x).1.numPieces + 2 ≤ N ∧
            Φ _ g' (runWord h _ hv x).1.bottom
  | [], hv, x, g, π, hx, hg, hN, hΦ => by
    have e : runWord h (braidSlices u ([] : BraidWord m)) hv x = x := runWord_nil h hv x
    rw [e]
    refine ⟨g, π, ?_, hg, hN, hΦ⟩
    simp only [BraidGroup.ofWord_nil, braidValue_one, Units.val_one, mul_one, map_one, inv_one,
      Equiv.Perm.one_apply]
    exact hx
  | c :: Q, hv, x, g, π, hx, hg, hN, hΦ => by
    obtain ⟨g₁, π₁, h₁, hg₁, hN₁, hΦ₁⟩ :=
      IsLineValue.braid Φ hu Q (isPath_braidSlices u Q) x g π hx hg hN hΦ
    have e : runWord h (braidSlices u (c :: Q)) hv x = runWord h _ (isPath_crossingAt _ _ _)
        (runWord h _ (isPath_braidSlices u Q) x) :=
      runWord_append h _ _ _ _ hv x
    have hi : (c.1 : ℕ) + 1 < (braidEnds u Q).length := by simp [hu]; omega
    set τ := BraidGroup.toPerm (BraidGroup.ofWord Q) with hτ
    have hperm : BraidGroup.toPerm (BraidGroup.ofWord (c :: Q)) =
        Equiv.swap (BraidGroup.left c.1) (BraidGroup.right c.1) * τ := by
      rw [BraidGroup.ofWord_cons, map_mul]
      cases c.2 <;> simp [τ]
    obtain ⟨g₂, π₂, h₂⟩ := h₁.crossingAt hi (isPath_crossingAt _ _ c.2)
      ((Equiv.injective τ⁻¹).comp (Fin.cast_injective _)) hg₁ hN₁
      (fun j ↦ (BraidGroup.toPerm (BraidGroup.ofWord (c :: Q)))⁻¹
        (Fin.cast (length_braidEnds_of_length u (c :: Q) hu) j)) (fun j j' hj ↦ by
          simp only [Function.comp_apply, hperm, mul_inv_rev, Equiv.Perm.mul_apply, Equiv.swap_inv]
          congr 1
          refine Fin.ext ?_
          have hcast : ((Fin.cast (length_braidEnds_of_length u (c :: Q) hu) j : Fin m) : ℕ) = j :=
            rfl
          simp only [Equiv.swap_apply_def, BraidGroup.left, BraidGroup.right, Fin.ext_iff,
            Fin.val_cast, apply_ite Fin.val, hcast] at hj ⊢
          split_ifs at hj ⊢ <;> omega) Φ hΦ₁
    · rw [e]
      refine ⟨g₂, π₂, ?_⟩
      have hV : ((braidValue h (BraidGroup.ofWord (c :: Q)) : (RootPower D.a d m)ˣ) :
          RootPower D.a d m) = ↑(braidValue h (BraidGroup.ofWord Q)) *
          ↑(if c.2 then legBead h (τ⁻¹ (BraidGroup.right c.1)) (τ⁻¹ (BraidGroup.left c.1))
            else (legBead h (τ⁻¹ (BraidGroup.left c.1)) (τ⁻¹ (BraidGroup.right c.1)))⁻¹ :
              (RootPower D.a d m)ˣ) := by
        rw [BraidGroup.ofWord_cons, braidValue_mul, Units.val_mul, ← hτ]
        generalize τ⁻¹ = σ
        cases c.2 <;> simp [braidValue_σ, braidValue_inv_σ, legPermute_legBead]
      rw [hV, ← mul_assoc]
      exact h₂

end Canon.FormalQuantumGroup

end
