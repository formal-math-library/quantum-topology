import Canon.Other.Proofs.Lemmas.Knot.Tangle.GridSlices
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColourAdditivity
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationBlocks
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationTurn

/-!
# Words of blocks of strands

A word in which the strand of each label is replaced by a block of parallel strands, each letter
by the grid of its two blocks, acts as the word itself, each label having the tensor product of
its block for its module.

## Main definitions

* `Canon.UnrolledWeightModule.blockColour`, `Canon.BraidWord.blockWordLetters`

## Main results

* `Canon.UnrolledWeightModule.evalPath_blockWordLetters`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon

namespace BraidWord

open SlicedTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} {n : ℕ}

/-- The slices of a word are those of its list of numbers. -/
theorem wordSlices_eq_natSlices : ∀ (w : BraidWord (n + 1)) (c : Fin (n + 1) → κ),
    wordSlices (Coupon := Coupon) c w = natSlices (upEnds c) (w.map fun a => ((a.1 : ℕ), a.2)) ∧
      natEnds (upEnds c) (w.map fun a => ((a.1 : ℕ), a.2)) = upEnds (topColours c w)
  | [], _ => ⟨rfl, rfl⟩
  | l :: w, c => by
    have h : (upEnds c).drop l.1 =
        (c l.1.castSucc, true) :: (c l.1.succ, true) :: (upEnds c).drop (l.1 + 2) := by
      conv_lhs => rw [← src_letterSlice (Coupon := Coupon) c l]
      simp only [letterSlice, Slice.src, Generator.src]
      rw [List.drop_left' (by simp [upEnds_eq_ofFn]; omega)]
      rfl
    have h' : (upEnds c).take l.1 ++
        (c l.1.succ, true) :: (c l.1.castSucc, true) :: (upEnds c).drop (l.1 + 2) =
        upEnds (coloursAbove c l.1) := by
      rw [← tgt_letterSlice (Coupon := Coupon) c l]
      rfl
    simp only [List.map_cons, natSlices, natEnds, h, h', wordSlices_cons, topColours_cons]
    obtain ⟨e₁, e₂⟩ := wordSlices_eq_natSlices w (coloursAbove c l.1)
    exact ⟨congrArg (_ :: ·) e₁, e₂⟩

variable {κ' : Type*} (B : κ → List (TangleEnd κ'))

/-- The grid of the two blocks at a letter. -/
def letterGrid (c : Fin (n + 1) → κ) (l : Fin n × Bool) : List (ℕ × Bool) :=
  ((revGrid (B (c l.1.succ)).length (B (c l.1.castSucc)).length).map (·, l.2)).map
    (Prod.map ((((upEnds c).take l.1).flatMap fun e => B e.1).length + ·) _root_.id)

/-- The letters of a word whose strands are replaced by blocks, the first letter lowest. -/
def blockWordLetters : ∀ (_ : Fin (n + 1) → κ) (_ : BraidWord (n + 1)), List (ℕ × Bool)
  | _, [] => []
  | c, l :: w => letterGrid B c l ++ blockWordLetters (coloursAbove c l.1) w

end BraidWord

namespace UnrolledWeightModule

open ADO BraidWord SlicedTangle

variable {r : ℕ} [r.AtLeastTwo] {κ : Type} (B : κ → List (TangleEnd (UnrolledWeightModule r)))

/-- The tensor product of the block of a label. -/
abbrev blockColour (k : κ) : UnrolledWeightModule r := endsObject id (B k)

theorem blockEnds_upEnds {m : ℕ} (c : Fin m → κ) :
    blockEnds B (upEnds c) = upEnds (blockColour B ∘ c) := by
  simp [blockEnds, upEnds_eq_ofFn, List.map_ofFn, Function.comp_def]

/-- A crossing of two blocks among others, on lines given by equations. -/
theorem evalPath_blockCrossing_of_eq (a b : TangleEnd κ) (o : Bool) (k lft : List (TangleEnd κ))
    {s t : List (TangleEnd κ)} (hs : s = lft ++ a :: b :: k) (ht : t = lft ++ b :: a :: k)
    {x : Slice _ (CouponColour (UnrolledWeightModule r))}
    (hx : x = ⟨blockEnds B lft, .crossing (endsObject id (B a.1), true)
      (endsObject id (B b.1), true) o, blockEnds B k⟩)
    (hp : IsPath (blockLine B s) ((braidWord o (B a.1) (B b.1)).map
      (Slice.whisker · (blockLine B lft) (blockLine B k))) (blockLine B t))
    (hq : IsPath (blockEnds B s) [x] (blockEnds B t)) :
    evalPath id couponMap _ hp ≫ (blockIso B t).hom =
      (blockIso B s).hom ≫ evalPath id couponMap _ hq := by
  subst hs; subst ht; subst hx
  exact evalPath_blockCrossing B couponMap a b o k lft rfl hp hq

/-- **A word of blocks acts as the word of the tensor products.** -/
theorem evalPath_blockWordLetters {n : ℕ} : ∀ (w : BraidWord (n + 1)) (c : Fin (n + 1) → κ),
    natEnds (blockLine B (upEnds c)) (blockWordLetters B c w) = blockLine B
        (upEnds (topColours c w)) ∧
      ∃ (hp : IsPath (blockLine B (upEnds c))
          (natSlices (Coupon := CouponColour (UnrolledWeightModule r)) (blockLine B (upEnds c))
            (blockWordLetters B c w)) (blockLine B (upEnds (topColours c w))))
        (hq : IsPath (blockEnds B (upEnds c))
          (wordSlices (Coupon := CouponColour (UnrolledWeightModule r)) (blockColour B ∘ c) w)
          (blockEnds B (upEnds (topColours c w)))),
        evalPath id couponMap _ hp ≫ (blockIso B (upEnds (topColours c w))).hom =
          (blockIso B (upEnds c)).hom ≫ evalPath id couponMap _ hq
  | [], c => ⟨rfl, rfl, rfl, (Category.id_comp _).trans (Category.comp_id _).symm⟩
  | l :: w, c => by
    obtain ⟨hend, hp₂, hq₂, ih⟩ := evalPath_blockWordLetters w (coloursAbove c l.1)
    let lft := (upEnds c).take l.1
    let k := (upEnds c).drop (l.1 + 2)
    let a : TangleEnd κ := (c l.1.castSucc, true)
    let b : TangleEnd κ := (c l.1.succ, true)
    have hc : upEnds c = lft ++ a :: b :: k :=
      (src_letterSlice (Coupon := NoCoupon κ) c l).symm
    have hc' : upEnds (coloursAbove c l.1) = lft ++ b :: a :: k :=
      (tgt_letterSlice (Coupon := NoCoupon κ) c l).symm
    have hline : blockLine B (upEnds c) = blockLine B lft ++ ((B a.1 ++ B b.1) ++
        blockLine B k) := by
      rw [hc]
      simp [blockLine]
    have hline' : blockLine B lft ++ ((B b.1 ++ B a.1) ++ blockLine B k) =
        blockLine B (upEnds (coloursAbove c l.1)) := by
      rw [hc']
      simp [blockLine]
    obtain ⟨g₁, g₂⟩ := natSlices_window (Coupon := CouponColour (UnrolledWeightModule r))
      (blockLine B lft) (B a.1 ++ B b.1) (blockLine B k)
      ((revGrid (B b.1).length (B a.1).length).map (·, l.2)) (by
        intro y hy
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
        have := add_two_le_of_mem_revGrid hi
        rw [List.length_append]
        simp only
        omega)
    obtain ⟨giso, gend⟩ := wordIsotopic_revGrid (Coupon := CouponColour (UnrolledWeightModule r))
      l.2 (B a.1) (B b.1)
    have hgrid : letterGrid B c l = ((revGrid (B b.1).length (B a.1).length).map (·, l.2)).map
        (Prod.map ((blockLine B lft).length + ·) _root_.id) := rfl
    rw [gend, hline'] at g₂
    have hend₁ : natEnds (blockLine B (upEnds c)) (letterGrid B c l) =
        blockLine B (upEnds (coloursAbove c l.1)) := by
      rw [hline, hgrid, g₂]
    have hslices : natSlices (Coupon := CouponColour (UnrolledWeightModule r))
        (blockLine B (upEnds c))
        (blockWordLetters B c (l :: w)) =
        (natSlices (B a.1 ++ B b.1) ((revGrid (B b.1).length (B a.1).length).map (·, l.2))).map
            (Slice.whisker · (blockLine B lft) (blockLine B k)) ++
          natSlices (blockLine B (upEnds (coloursAbove c l.1)))
            (blockWordLetters B (coloursAbove c l.1) w) := by
      rw [blockWordLetters, natSlices_append, hend₁]
      refine congrArg (· ++ _) ?_
      rw [hline, hgrid, g₁]
    refine ⟨by rw [blockWordLetters, natEnds_append, hend₁]; exact hend, ?_⟩
    have hgw := giso.whisker (blockLine B lft) (blockLine B k)
    have hsrc : blockLine B lft ++ ((B a.1 ++ B b.1) ++ blockLine B k) = blockLine B (upEnds c) :=
      hline.symm
    have hgw' := hgw.cast hsrc hline'
    obtain ⟨hpg, hpb, heq⟩ := hgw'
    have heval : evalPath id couponMap _ hpg = evalPath id couponMap _ hpb :=
      eval_eq_of_equivalent (respectsCouponMoves id couponMap) heq
    let x : Slice _ (CouponColour (UnrolledWeightModule r)) :=
      letterSlice (blockColour B ∘ c) l
    have hx : x = ⟨blockEnds B lft, .crossing (endsObject id (B a.1), true)
        (endsObject id (B b.1), true) l.2, blockEnds B k⟩ := by
      simp only [x, letterSlice, ← blockEnds_upEnds, lft, k, blockEnds, List.map_take,
          List.map_drop]
      rfl
    have hq₁ : IsPath (blockEnds B (upEnds c)) [x] (blockEnds B (upEnds (coloursAbove c l.1))) := by
      rw [blockEnds_upEnds, blockEnds_upEnds]
      exact ⟨src_letterSlice _ _, tgt_letterSlice _ _⟩
    have hq : IsPath (blockEnds B (upEnds c))
        (wordSlices (Coupon := CouponColour (UnrolledWeightModule r)) (blockColour B ∘ c) (l :: w))
        (blockEnds B (upEnds (topColours c (l :: w)))) := hq₁.append hq₂
    have hp : IsPath (blockLine B (upEnds c))
        (natSlices (Coupon := CouponColour (UnrolledWeightModule r)) (blockLine B (upEnds c))
          (blockWordLetters B c (l :: w))) (blockLine B (upEnds (topColours c (l :: w)))) :=
      hslices ▸ hpg.append hp₂
    refine ⟨hp, hq, ?_⟩
    have step := evalPath_blockCrossing_of_eq B a b l.2 k lft hc hc' hx hpb hq₁
    have e₁ := (evalPath_heq_eq id couponMap hslices.symm (hpg.append hp₂)).trans
      (evalPath_append id couponMap hpg hp₂ (hpg.append hp₂))
    refine (congrArg (· ≫ (blockIso B (upEnds (topColours c (l :: w)))).hom) e₁).trans ?_
    refine (congrArg (fun z => (z ≫ evalPath id couponMap _ hp₂) ≫
      (blockIso B (upEnds (topColours (coloursAbove c l.1) w))).hom) heval).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (evalPath id couponMap _ hpb ≫ ·) ih).trans ?_
    rw [← Category.assoc, step, Category.assoc]
    exact congrArg ((blockIso B (upEnds c)).hom ≫ ·)
      (evalPath_append id couponMap hq₁ hq₂ hq).symm

end UnrolledWeightModule

end Canon
