import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Basic

/-!
# Layered words and words of curls

When every strand has its own depth, the word of crossings that brings one order of the strands
into another depends, up to isotopy, on the two orders alone: such words compose. Curls add and
slide through crossings, and a block of neighbouring strands crosses the others as one bundle.

## Main results

* `Canon.Skein.RibbonLevel.wordIsotopic_layeredWord_comp`: layered words compose.
* `Canon.Skein.RibbonLevel.wordIsotopic_curlsWord_layeredWord`: curls slide through layered words.
* `Canon.Skein.RibbonLevel.wordIsotopic_layeredWord_block`: a block crosses as one bundle.
* `Canon.Skein.RibbonLevel.wordIsotopic_blockWord_natural`: any word slides along a bundle.
-/

noncomputable section

namespace Canon.Skein.RibbonLevel

open SlicedTangle

universe u v w w'

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} {ι : Type w}
  (e : ι → TangleEnd κ)

private theorem whisker_mk (l r l' r' : List (TangleEnd κ)) (g : Generator κ Coupon) :
    (⟨l, g, r⟩ : Slice κ Coupon).whisker l' r' = ⟨l' ++ l, g, r ++ r'⟩ := rfl

private theorem comp_whisker (l r l' r' : List (TangleEnd κ)) :
    ((fun x : Slice κ Coupon => x.whisker l' r') ∘ fun x : Slice κ Coupon => x.whisker l r) =
      fun x : Slice κ Coupon => x.whisker (l' ++ l) (r ++ r') := by
  funext x
  exact x.whisker_whisker l r l' r'

section Pull

variable (over : ι → ι → Bool)

theorem isPath_pullWord (a : ι) (A : List ι) :
    IsPath (Coupon := Coupon) (A.map e ++ [e a]) (pullWord e over a A) (e a :: A.map e) := by
  induction A with
  | nil => rfl
  | cons x A ih =>
    refine IsPath.append (t := e x :: e a :: A.map e) ?_ ?_
    · simpa using ih.whisker [e x] []
    · simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]

theorem pullWord_append (a : ι) (A B : List ι) :
    pullWord (Coupon := Coupon) e over a (A ++ B) =
      (pullWord e over a B).map (Slice.whisker · (A.map e) []) ++
        (pullWord e over a A).map (Slice.whisker · [] (B.map e)) := by
  induction A with
  | nil => simp [pullWord]
  | cons x A ih => simp [pullWord, ih, comp_whisker, whisker_mk]

theorem pullWord_congr {over' : ι → ι → Bool} {a : ι} {A : List ι}
    (h : ∀ x ∈ A, over x a = over' x a) :
    pullWord (Coupon := Coupon) e over a A = pullWord e over' a A := by
  induction A with
  | nil => rfl
  | cons x A ih =>
    simp [pullWord, ih fun y hy => h y (List.mem_cons_of_mem x hy), h x List.mem_cons_self]

theorem pullWord_map {ι' : Type w'} (e' : ι' → TangleEnd κ) (over' : ι' → ι' → Bool)
    (f : ι → ι') (a : ι) (A : List ι) :
    pullWord (Coupon := Coupon) e' over' (f a) (A.map f) =
      pullWord (e' ∘ f) (fun x y => over' (f x) (f y)) a A := by
  induction A with
  | nil => rfl
  | cons x A ih => simp [pullWord, ih]

end Pull

section Layered

variable [DecidableEq ι] (over : ι → ι → Bool)

@[simp]
theorem layeredWord_nil_right (l : List ι) :
    layeredWord (Coupon := Coupon) e over l [] = [] := by
  simp [layeredWord]

/-- The first strand of the new order is pulled across those before it. -/
theorem layeredWord_split {a : ι} {A B m : List ι} (ha : a ∉ A) :
    layeredWord (Coupon := Coupon) e over (A ++ a :: B) (a :: m) =
      (pullWord e over a A).map (Slice.whisker · [] (B.map e)) ++
        (layeredWord e over (A ++ B) m).map (Slice.whisker · [e a] []) := by
  have hA : ∀ x ∈ A, (x != a) = true := fun x hx => bne_iff_ne.2 fun h => ha (h ▸ hx)
  rw [layeredWord, List.takeWhile_append_of_pos hA, List.dropWhile_append_of_pos hA,
    List.erase_append_right _ ha]
  simp

theorem isPath_layeredWord {l m : List ι} (h : l.Perm m) :
    IsPath (Coupon := Coupon) (l.map e) (layeredWord e over l m) (m.map e) := by
  induction m generalizing l with
  | nil => simp [h.eq_nil, IsPath]
  | cons a m ih =>
    obtain ⟨A, B, ha, rfl, -⟩ := List.exists_erase_eq (h.symm.subset List.mem_cons_self)
    rw [layeredWord_split e over ha]
    refine IsPath.append (t := e a :: (A ++ B).map e) ?_ ?_
    · simpa using (isPath_pullWord e over a A).whisker [] (B.map e)
    · simpa using (ih (List.perm_middle.symm.trans h).cons_inv).whisker [e a] []

@[simp]
theorem layeredWord_self (l : List ι) : layeredWord (Coupon := Coupon) e over l l = [] := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simpa [pullWord, ih] using layeredWord_split (Coupon := Coupon) e over (a := a) (A := [])
      (B := l) (m := l) (by simp)

/-- Strands that keep their places on the left may be left out. -/
theorem layeredWord_append_left (P l m : List ι) :
    layeredWord (Coupon := Coupon) e over (P ++ l) (P ++ m) =
      (layeredWord e over l m).map (Slice.whisker · (P.map e) []) := by
  induction P with
  | nil => simp
  | cons a P ih =>
    simpa [pullWord, ih, comp_whisker] using
      layeredWord_split (Coupon := Coupon) e over (a := a) (A := []) (B := P ++ l) (m := P ++ m)
        (by simp)

/-- Two neighbours that change places give one crossing. -/
theorem layeredWord_swap {i j : ι} (h : i ≠ j) (A B : List ι) :
    layeredWord (Coupon := Coupon) e over (A ++ i :: j :: B) (A ++ j :: i :: B) =
      [⟨A.map e, .crossing (e i) (e j) (over i j), B.map e⟩] := by
  rw [layeredWord_append_left, show i :: j :: B = [i] ++ j :: B from rfl,
    layeredWord_split e over (by simpa using h.symm)]
  simp [pullWord, whisker_mk]

/-- A layered word sees only who is on top among the pairs that change order. -/
theorem layeredWord_congr {over' : ι → ι → Bool} {l m : List ι} (hp : l.Perm m)
    (h : ∀ x y, [x, y].Sublist l → [y, x].Sublist m → over x y = over' x y) :
    layeredWord (Coupon := Coupon) e over l m = layeredWord e over' l m := by
  induction m generalizing l with
  | nil => simp
  | cons a m ih =>
    obtain ⟨A, B, ha, rfl, -⟩ := List.exists_erase_eq (hp.symm.subset List.mem_cons_self)
    have hp' : (A ++ B).Perm m := (List.perm_middle.symm.trans hp).cons_inv
    rw [layeredWord_split e over ha, layeredWord_split e over' ha,
      pullWord_congr e over fun x hx => h x a
        ((List.singleton_sublist.2 hx).append (List.singleton_sublist.2 List.mem_cons_self))
        ((List.singleton_sublist.2 (hp'.subset (List.mem_append_left B hx))).cons_cons a),
      ih hp' fun x y hl hm =>
        h x y (hl.trans ((List.sublist_cons_self a B).append_left A)) (hm.cons a)]

/-- Layered words do not see the names of the strands. -/
theorem layeredWord_map {ι' : Type w'} [DecidableEq ι'] (e' : ι' → TangleEnd κ)
    (over' : ι' → ι' → Bool) {f : ι → ι'} (hf : Function.Injective f) (l m : List ι) :
    layeredWord (Coupon := Coupon) e' over' (l.map f) (m.map f) =
      layeredWord (e' ∘ f) (fun x y => over' (f x) (f y)) l m := by
  induction m generalizing l with
  | nil => simp
  | cons a m ih =>
    have hp : ((fun x => x != f a) ∘ f) = fun x => x != a := by
      funext x
      by_cases hx : x = a
      · simp [hx]
      · exact (bne_iff_ne.2 (hf.ne hx)).trans (bne_iff_ne.2 hx).symm
    rw [List.map_cons, layeredWord, layeredWord, List.takeWhile_map, List.dropWhile_map, hp,
      ← List.map_tail, ← List.map_erase hf, pullWord_map, ih]
    simp

end Layered

section Key

variable [DecidableEq ι] {α : Type w'} [LinearOrder α] (k : ι → α)

/-- The third move for three strands of different depths in any order. -/
private theorem wordIsotopic_triangle (a b c : TangleEnd κ) {o₁ o₂ o₃ : Bool}
    (h : o₁ = o₂ ∨ o₂ = o₃) :
    WordIsotopic (Coupon := Coupon) [a, b, c] [c, b, a]
      [⟨[], .crossing a b o₁, [c]⟩, ⟨[b], .crossing a c o₂, []⟩, ⟨[], .crossing b c o₃, [a]⟩]
      [⟨[a], .crossing b c o₃, []⟩, ⟨[], .crossing a c o₂, [b]⟩, ⟨[c], .crossing a b o₁, []⟩] := by
  rcases h with rfl | rfl
  · have hp : IsPath (Coupon := Coupon) [b, c] [⟨[], .crossing b c o₃, []⟩] [c, b] := by
      simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
    simpa [braidWord, passRight, whisker_mk] using
      (wordIsotopic_braidWord_natural_right (Coupon := Coupon) o₁ [a] hp).symm
  · have hp : IsPath (Coupon := Coupon) [a, b] [⟨[], .crossing a b o₁, []⟩] [b, a] := by
      simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
    simpa [braidWord, passRight, whisker_mk] using
      wordIsotopic_braidWord_natural_left (Coupon := Coupon) o₂ [c] hp

/-- A crossing of neighbours before a layered word is absorbed by it. -/
theorem wordIsotopic_swap_layeredWord {A B : List ι} {x y : ι} {n : List ι}
    (hn : (A ++ x :: y :: B).Perm n) (hd : (A ++ x :: y :: B).Nodup)
    (hk : Set.InjOn k {i | i ∈ A ++ x :: y :: B}) :
    WordIsotopic (Coupon := Coupon) ((A ++ x :: y :: B).map e) (n.map e)
      (⟨A.map e, .crossing (e x) (e y) (decide (k y < k x)), B.map e⟩ ::
        layeredWord e (fun i j => decide (k j < k i)) (A ++ y :: x :: B) n)
      (layeredWord e (fun i j => decide (k j < k i)) (A ++ x :: y :: B) n) := by
  induction n generalizing A B with
  | nil => simpa using hn.length_eq
  | cons c n ih =>
    set over : ι → ι → Bool := fun i j => decide (k j < k i) with hover
    have hp' : (A ++ y :: x :: B).Perm (c :: n) :=
      ((List.Perm.swap x y B).append_left A).trans hn
    have hxy : k x ≠ k y := fun h => by
      have e' : x = y := hk (by simp) (by simp) h
      simp [List.nodup_append, e'] at hd
    have hanti : decide (k x < k y) = !decide (k y < k x) := by
      rcases hxy.lt_or_gt with h | h <;> simp [h, h.not_gt]
    by_cases hcA : c ∈ A
    · obtain ⟨A₁, A₂, hc, rfl, -⟩ := List.exists_erase_eq hcA
      have hn' : (A₁ ++ A₂ ++ x :: y :: B).Perm n := by
        simpa using ((List.perm_middle (l₁ := A₁) (a := c) (l₂ := A₂ ++ x :: y :: B)).symm.trans
          (show (A₁ ++ c :: (A₂ ++ x :: y :: B)).Perm (c :: n) by simpa using hn)).cons_inv
      have sub : (A₁ ++ A₂ ++ x :: y :: B).Sublist (A₁ ++ c :: A₂ ++ x :: y :: B) := by
        simp
      have h := (ih hn' (hd.sublist sub) (hk.mono fun _ hi => sub.subset hi)).whisker [e c] []
      have hpull := isPath_pullWord (Coupon := Coupon) e over c A₁
      have hrest : IsPath (Coupon := Coupon)
          (e c :: (A₁.map e ++ (A₂.map e ++ e y :: e x :: B.map e)))
          ((layeredWord e over (A₁ ++ A₂ ++ y :: x :: B) n).map (Slice.whisker · [e c] []))
          (e c :: n.map e) := by
        simpa using (isPath_layeredWord (Coupon := Coupon) e over
          (((List.Perm.swap x y B).append_left (A₁ ++ A₂)).trans hn')).whisker [e c] []
      have hcross : IsPath (Coupon := Coupon) [e x, e y]
          [⟨[], .crossing (e x) (e y) (over x y), []⟩] [e y, e x] := by
        simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
      have h₁ := (((wordIsotopic_comm hpull hcross (A₂.map e)).symm.whisker [] (B.map e)).cast
        (s' := (A₁ ++ c :: A₂ ++ x :: y :: B).map e)
        (t' := e c :: (A₁.map e ++ (A₂.map e ++ e y :: e x :: B.map e)))
        (by simp) (by simp)).appendRight hrest
      have h₂ := h.appendLeft (u := (A₁ ++ c :: A₂ ++ x :: y :: B).map e)
        (v := (pullWord e over c A₁).map
          (Slice.whisker · [] ((A₂ ++ x :: y :: B).map e)))
        (by simpa using hpull.whisker [] ((A₂ ++ x :: y :: B).map e))
      simp only [List.map_append, List.map_cons, List.map_nil, map_whisker_map_whisker,
        whisker_mk, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
        at h₁ h₂
      simp only [List.append_assoc, List.cons_append]
      rw [layeredWord_split e over hc, layeredWord_split e over hc]
      simpa [comp_whisker, whisker_mk] using h₁.trans (h₂.cast rfl (by simp))
    by_cases hcx : c = x
    · subst hcx
      have ha : c ∉ A ++ [y] := by
        simp only [List.mem_append, List.mem_singleton, not_or]
        exact ⟨hcA, fun h => hxy (congrArg k h)⟩
      rw [show A ++ y :: c :: B = (A ++ [y]) ++ c :: B by simp, layeredWord_split e over ha,
        layeredWord_split e over hcA, pullWord_append]
      have hrest : IsPath (Coupon := Coupon) ((A ++ c :: y :: B).map e)
          ((pullWord e over c A).map (Slice.whisker · [] ((y :: B).map e)) ++
            (layeredWord e over (A ++ y :: B) n).map (Slice.whisker · [e c] []))
          ((c :: n).map e) := by
        simpa [layeredWord_split e over hcA] using isPath_layeredWord (Coupon := Coupon) e over hn
      have h := (((WordIsotopic.of_move (s := [e c, e y]) (t := [e c, e y])
        (Or.inl (Move.crossingPair (Coupon := Coupon) (e c) (e y) (over c y)))
        (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) rfl).whisker
          (A.map e) (B.map e)).cast (s' := (A ++ c :: y :: B).map e)
          (t' := (A ++ c :: y :: B).map e) (by simp) (by simp)).appendRight hrest
      simpa [pullWord, hanti, comp_whisker, whisker_mk, hover] using h
    by_cases hcy : c = y
    · subst hcy
      have ha : c ∉ A ++ [x] := by simp [hcA, hcx]
      refine WordIsotopic.cast (s := (A ++ [x] ++ c :: B).map e) ?_ (by simp) rfl
      rw [show A ++ x :: c :: B = (A ++ [x]) ++ c :: B by simp,
        layeredWord_split e over ha, layeredWord_split e over hcA]
      refine WordIsotopic.of_eq ?_ (by simp [pullWord_append, pullWord, comp_whisker,
        whisker_mk, hover])
      refine ⟨by simp [Slice.src, Generator.src], ?_⟩
      simpa [Slice.tgt, Generator.tgt, layeredWord_split e over hcA] using
        isPath_layeredWord (Coupon := Coupon) e over hp'
    have hcB : c ∈ B := by
      simpa [hcA, hcx, hcy] using hn.symm.subset List.mem_cons_self
    obtain ⟨B₁, B₂, hc, rfl, -⟩ := List.exists_erase_eq hcB
    have hn' : (A ++ x :: y :: (B₁ ++ B₂)).Perm n := by
      simpa using ((List.perm_middle (l₁ := A ++ x :: y :: B₁) (a := c) (l₂ := B₂)).symm.trans
        (show (A ++ x :: y :: B₁ ++ c :: B₂).Perm (c :: n) by simpa using hn)).cons_inv
    have sub : (A ++ x :: y :: (B₁ ++ B₂)).Sublist (A ++ x :: y :: (B₁ ++ c :: B₂)) := by
      simp
    have h := (ih hn' (hd.sublist sub) (hk.mono fun _ hi => sub.subset hi)).whisker [e c] []
    have hA : c ∉ A ++ x :: y :: B₁ := by simp [hcA, hcx, hcy, hc]
    have hA' : c ∉ A ++ y :: x :: B₁ := by simp [hcA, hcx, hcy, hc]
    have hpB := isPath_pullWord (Coupon := Coupon) e over c B₁
    have hpA := isPath_pullWord (Coupon := Coupon) e over c A
    have hcross : IsPath (Coupon := Coupon) [e x, e y]
        [⟨[], .crossing (e x) (e y) (over x y), []⟩] [e y, e x] := by
      simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
    have hor : over x y = over x c ∨ over x c = over y c := by
      have hkc : k x ≠ k c ∧ k y ≠ k c :=
        ⟨fun h => hcx (hk (by simp) (by simp) h).symm,
          fun h => hcy (hk (by simp) (by simp) h).symm⟩
      simp only [hover]
      rcases hxy.lt_or_gt with h | h <;> rcases hkc.1.lt_or_gt with h' | h' <;>
        rcases hkc.2.lt_or_gt with h'' | h'' <;>
        simp [h, h', h'', h.not_gt, h'.not_gt, h''.not_gt] <;> order
    have hrest : IsPath (Coupon := Coupon)
        (e c :: (A.map e ++ e y :: e x :: (B₁.map e ++ B₂.map e)))
        ((layeredWord e over (A ++ y :: x :: (B₁ ++ B₂)) n).map (Slice.whisker · [e c] []))
        (e c :: n.map e) := by
      simpa using (isPath_layeredWord (Coupon := Coupon) e over
        (((List.Perm.swap x y (B₁ ++ B₂)).append_left A).trans hn')).whisker [e c] []
    have hmid : IsPath (Coupon := Coupon)
        (A.map e ++ e y :: e x :: e c :: (B₁.map e ++ B₂.map e))
        [⟨A.map e ++ [e y], .crossing (e x) (e c) (over x c), B₁.map e ++ B₂.map e⟩,
          ⟨A.map e, .crossing (e y) (e c) (over y c), e x :: (B₁.map e ++ B₂.map e)⟩]
        (A.map e ++ e c :: e y :: e x :: (B₁.map e ++ B₂.map e)) := by
      simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
    have hpA' : IsPath (Coupon := Coupon)
        (A.map e ++ e c :: e y :: e x :: (B₁.map e ++ B₂.map e))
        ((pullWord e over c A).map
          (Slice.whisker · [] (e y :: e x :: (B₁.map e ++ B₂.map e))))
        (e c :: (A.map e ++ e y :: e x :: (B₁.map e ++ B₂.map e))) := by
      simpa using hpA.whisker [] (e y :: e x :: (B₁.map e ++ B₂.map e))
    have h₁ := ((((wordIsotopic_comm hcross hpB []).whisker (A.map e) (B₂.map e)).cast
      (s' := (A ++ x :: y :: (B₁ ++ c :: B₂)).map e)
      (t' := A.map e ++ e y :: e x :: e c :: (B₁.map e ++ B₂.map e))
      (by simp) (by simp)).appendRight (hmid.append (hpA'.append hrest)))
    have hl : IsPath (Coupon := Coupon) ((A ++ x :: y :: (B₁ ++ c :: B₂)).map e)
        ((pullWord e over c B₁).map (Slice.whisker · (A.map e ++ [e x, e y]) (B₂.map e)))
        (A.map e ++ e x :: e y :: e c :: (B₁.map e ++ B₂.map e)) := by
      simpa using hpB.whisker (A.map e ++ [e x, e y]) (B₂.map e)
    have h₂ := ((((wordIsotopic_triangle (Coupon := Coupon) (e x) (e y) (e c) hor).whisker
      (A.map e) (B₁.map e ++ B₂.map e)).cast
      (s' := A.map e ++ e x :: e y :: e c :: (B₁.map e ++ B₂.map e))
      (t' := A.map e ++ e c :: e y :: e x :: (B₁.map e ++ B₂.map e))
      (by simp) (by simp)).appendRight (hpA'.append hrest)).appendLeft hl
    have hm : IsPath (Coupon := Coupon)
        (A.map e ++ e x :: e y :: e c :: (B₁.map e ++ B₂.map e))
        [⟨A.map e ++ [e x], .crossing (e y) (e c) (over y c), B₁.map e ++ B₂.map e⟩,
          ⟨A.map e, .crossing (e x) (e c) (over x c), e y :: (B₁.map e ++ B₂.map e)⟩]
        (A.map e ++ e c :: e x :: e y :: (B₁.map e ++ B₂.map e)) := by
      simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
    have h₃ := ((((wordIsotopic_comm hpA hcross []).symm.whisker [] (B₁.map e ++ B₂.map e)).cast
      (s' := A.map e ++ e c :: e x :: e y :: (B₁.map e ++ B₂.map e))
      (t' := e c :: (A.map e ++ e y :: e x :: (B₁.map e ++ B₂.map e)))
      (by simp) (by simp)).appendRight hrest).appendLeft (hl.append hm)
    have h₄ := h.appendLeft (u := (A ++ x :: y :: (B₁ ++ c :: B₂)).map e)
      (v := (pullWord e over c (A ++ x :: y :: B₁)).map (Slice.whisker · [] (B₂.map e)))
      (by simpa using (isPath_pullWord (Coupon := Coupon) e over c
        (A ++ x :: y :: B₁)).whisker [] (B₂.map e))
    simp only [List.map_append, List.map_cons, List.map_nil, map_whisker_map_whisker, whisker_mk,
      pullWord_append, pullWord, List.append_assoc, List.cons_append, List.nil_append,
      List.append_nil] at h₁ h₂ h₃ h₄
    rw [show A ++ x :: y :: (B₁ ++ c :: B₂) = (A ++ x :: y :: B₁) ++ c :: B₂ by simp,
      show A ++ y :: x :: (B₁ ++ c :: B₂) = (A ++ y :: x :: B₁) ++ c :: B₂ by simp,
      layeredWord_split e over hA, layeredWord_split e over hA']
    simpa [pullWord_append, pullWord, comp_whisker, whisker_mk, hover] using
      h₁.trans (h₂.trans (h₃.trans h₄))

/-- Pulling a strand to the left before a layered word is absorbed by it. -/
theorem wordIsotopic_pullWord_layeredWord {a : ι} {A B P n : List ι}
    (hn : (P ++ (A ++ a :: B)).Perm n) (hd : (P ++ (A ++ a :: B)).Nodup)
    (hk : Set.InjOn k {i | i ∈ P ++ (A ++ a :: B)}) :
    WordIsotopic (Coupon := Coupon) ((P ++ (A ++ a :: B)).map e) (n.map e)
      ((pullWord e (fun i j => decide (k j < k i)) a A).map
          (Slice.whisker · (P.map e) (B.map e)) ++
        layeredWord e (fun i j => decide (k j < k i)) (P ++ a :: (A ++ B)) n)
      (layeredWord e (fun i j => decide (k j < k i)) (P ++ (A ++ a :: B)) n) := by
  induction A generalizing P with
  | nil => simpa [pullWord] using WordIsotopic.refl (isPath_layeredWord (Coupon := Coupon) e
      (fun i j => decide (k j < k i)) hn)
  | cons x A ih =>
    have h₂ := ih (P := P ++ [x]) (by simpa using hn) (by simpa using hd) (by simpa using hk)
    have hperm : (P ++ x :: a :: (A ++ B)).Perm (P ++ (x :: A ++ a :: B)) := by
      simpa using ((List.perm_middle (l₁ := A) (a := a) (l₂ := B)).symm.cons x).append_left P
    have h₁ := (wordIsotopic_swap_layeredWord (Coupon := Coupon) e k (hperm.trans hn)
      (hperm.nodup_iff.2 hd) (hk.mono fun _ hi => hperm.subset hi)).appendLeft
      (u := (P ++ (x :: A ++ a :: B)).map e)
      (v := (pullWord e (fun i j => decide (k j < k i)) a A).map
          (Slice.whisker · (P.map e ++ [e x]) (B.map e)))
      (by simpa using (isPath_pullWord (Coupon := Coupon) e (fun i j => decide (k j < k i))
        a A).whisker (P.map e ++ [e x]) (B.map e))
    simp only [List.map_append, List.map_cons, List.map_nil, map_whisker_map_whisker, whisker_mk,
      pullWord, List.append_assoc, List.cons_append, List.nil_append, List.append_nil] at h₁ h₂ ⊢
    exact h₁.trans h₂

/-- Layered words of one injective depth compose. -/
theorem wordIsotopic_layeredWord_comp {l m n : List ι} (h₁ : l.Perm m) (h₂ : m.Perm n)
    (hd : l.Nodup) (hk : Set.InjOn k {i | i ∈ l}) :
    WordIsotopic (Coupon := Coupon) (l.map e) (n.map e)
      (layeredWord e (fun i j => decide (k j < k i)) l m ++
        layeredWord e (fun i j => decide (k j < k i)) m n)
      (layeredWord e (fun i j => decide (k j < k i)) l n) := by
  set over : ι → ι → Bool := fun i j => decide (k j < k i) with hover
  suffices ∀ (P l m : List ι), l.Perm m → (P ++ m).Perm n → (P ++ l).Nodup →
      Set.InjOn k {i | i ∈ P ++ l} → WordIsotopic (Coupon := Coupon) ((P ++ l).map e) (n.map e)
        ((layeredWord e over l m).map (Slice.whisker · (P.map e) []) ++
          layeredWord e over (P ++ m) n) (layeredWord e over (P ++ l) n) by
    simpa using this [] l m h₁ (by simpa using h₂) (by simpa using hd) (by simpa using hk)
  intro P l m
  induction m generalizing P l with
  | nil =>
    intro hlm hn _ _
    obtain rfl : l = [] := hlm.eq_nil
    simpa using WordIsotopic.refl (isPath_layeredWord (Coupon := Coupon) e over hn)
  | cons a m ih =>
    intro hlm hn hd hk
    obtain ⟨A, B, ha, rfl, -⟩ := List.exists_erase_eq (hlm.symm.subset List.mem_cons_self)
    have hperm : ((P ++ [a]) ++ (A ++ B)).Perm (P ++ (A ++ a :: B)) := by
      simpa using (List.perm_middle (l₁ := A) (a := a) (l₂ := B)).symm.append_left P
    have h₁ := (ih (P ++ [a]) (A ++ B) (List.perm_middle.symm.trans hlm).cons_inv
      (by simpa using hn) (hperm.nodup_iff.2 hd)
      (hk.mono fun _ hi => hperm.subset hi)).appendLeft
      (u := (P ++ (A ++ a :: B)).map e)
      (v := (pullWord e over a A).map (Slice.whisker · (P.map e) (B.map e)))
      (by simpa using
        (isPath_pullWord (Coupon := Coupon) e over a A).whisker (P.map e) (B.map e))
    have h₂ := wordIsotopic_pullWord_layeredWord (Coupon := Coupon) e k
      ((hlm.append_left P).trans hn) hd hk
    rw [layeredWord_split e over ha]
    simp only [← hover, List.map_append, List.map_cons, List.map_nil, map_whisker_map_whisker,
      List.append_assoc, List.cons_append, List.nil_append, List.append_nil] at h₁ h₂ ⊢
    exact h₁.trans h₂

end Key

section Curls

/-- So many positive curls. -/
theorem curlPower_natCast (a : TangleEnd κ) (n : ℕ) :
    curlPower (Coupon := Coupon) a n = (List.replicate n (curlWord a true)).flatten := by
  rw [curlPower, Int.natAbs_natCast]
  cases n with
  | zero => rfl
  | succ n => rw [decide_eq_true (by omega : (0 : ℤ) < ((n + 1 : ℕ) : ℤ))]

/-- So many negative curls. -/
theorem curlPower_neg_natCast (a : TangleEnd κ) (n : ℕ) :
    curlPower (Coupon := Coupon) a (-n) = (List.replicate n (curlWord a false)).flatten := by
  rw [curlPower, Int.natAbs_neg, Int.natAbs_natCast,
    decide_eq_false (by omega : ¬(0 : ℤ) < -(n : ℤ))]

@[simp]
theorem curlPower_zero (a : TangleEnd κ) : curlPower (Coupon := Coupon) a 0 = [] := rfl

theorem isPath_curlPower (a : TangleEnd κ) (m : ℤ) :
    IsPath (Coupon := Coupon) [a] (curlPower a m) [a] := by
  unfold curlPower
  induction m.natAbs with
  | zero => rfl
  | succ n ih => exact IsPath.append (isPath_curlWord a _) ih

private theorem wordIsotopic_curlPower_succ (a : TangleEnd κ) (m : ℤ) :
    WordIsotopic (Coupon := Coupon) [a] [a] (curlPower a m ++ curlWord a true)
      (curlPower a (m + 1)) := by
  obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
  · refine .of_eq ((isPath_curlPower a _).append (isPath_curlWord a true)) ?_
    rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by simp, curlPower_natCast, curlPower_natCast,
      List.replicate_succ']
    simp
  · cases n with
    | zero =>
      refine .of_eq ((isPath_curlPower a _).append (isPath_curlWord a true)) ?_
      simp [curlPower]
    | succ n =>
      have h := (wordIsotopic_curlWord_cancel (Coupon := Coupon) a false).appendLeft
        (isPath_curlPower a (-(n : ℤ)))
      rw [show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by simp, curlPower_neg_natCast,
        curlPower_neg_natCast, List.replicate_succ']
      rw [curlPower_neg_natCast] at h
      simpa using h

/-- Curls on one strand add. -/
theorem wordIsotopic_curlPower_add (a : TangleEnd κ) (m n : ℤ) :
    WordIsotopic (Coupon := Coupon) [a] [a] (curlPower a m ++ curlPower a n)
      (curlPower a (m + n)) := by
  induction n using Int.induction_on with
  | zero => simpa using WordIsotopic.refl (isPath_curlPower (Coupon := Coupon) a m)
  | succ n ih =>
    have h₁ := (wordIsotopic_curlPower_succ (Coupon := Coupon) a (n : ℤ)).symm.appendLeft
      (isPath_curlPower a m)
    have h₂ := ih.appendRight (isPath_curlWord a true)
    simp only [List.append_assoc] at h₂
    simpa [add_assoc] using h₁.trans (h₂.trans (wordIsotopic_curlPower_succ a _))
  | pred n ih =>
    have back : ∀ j : ℤ, WordIsotopic (Coupon := Coupon) [a] [a]
        (curlPower a j ++ curlWord a false) (curlPower a (j - 1)) := fun j => by
      have h₁ := (wordIsotopic_curlPower_succ (Coupon := Coupon) a (j - 1)).symm.appendRight
        (isPath_curlWord a false)
      have h₂ := (wordIsotopic_curlWord_cancel (Coupon := Coupon) a true).appendLeft
        (isPath_curlPower a (j - 1))
      simp only [sub_add_cancel, List.append_assoc, List.append_nil, Bool.not_true] at h₁ h₂
      exact h₁.trans h₂
    have h₁ := (back (-(n : ℤ))).symm.appendLeft (isPath_curlPower a m)
    have h₂ := ih.appendRight (isPath_curlWord a false)
    simp only [List.append_assoc] at h₂
    simpa [add_sub_assoc] using h₁.trans (h₂.trans (back _))

theorem isPath_curlsWord (m : ι → ℤ) (l : List ι) :
    IsPath (Coupon := Coupon) (l.map e) (curlsWord e m l) (l.map e) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    refine IsPath.append (t := (i :: l).map e) ?_ ?_
    · simpa using (isPath_curlPower (e i) (m i)).whisker [] (l.map e)
    · simpa using ih.whisker [e i] []

theorem curlsWord_append (m : ι → ℤ) (A B : List ι) :
    curlsWord (Coupon := Coupon) e m (A ++ B) =
      (curlsWord e m A).map (Slice.whisker · [] (B.map e)) ++
        (curlsWord e m B).map (Slice.whisker · (A.map e) []) := by
  induction A with
  | nil => simp [curlsWord]
  | cons x A ih => simp [curlsWord, ih, comp_whisker]

theorem curlsWord_eq_nil {m : ι → ℤ} {l : List ι} (h : ∀ i ∈ l, m i = 0) :
    curlsWord (Coupon := Coupon) e m l = [] := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp [curlsWord, h i List.mem_cons_self, ih fun j hj => h j (List.mem_cons_of_mem i hj)]

theorem curlsWord_map {ι' : Type w'} (e' : ι' → TangleEnd κ) (f : ι → ι') (m : ι' → ℤ)
    (l : List ι) :
    curlsWord (Coupon := Coupon) e' m (l.map f) = curlsWord (e' ∘ f) (m ∘ f) l := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [curlsWord, ih]

/-- Curls on strands side by side add. -/
theorem wordIsotopic_curlsWord_add (m m' : ι → ℤ) (l : List ι) :
    WordIsotopic (Coupon := Coupon) (l.map e) (l.map e) (curlsWord e m l ++ curlsWord e m' l)
      (curlsWord e (m + m') l) := by
  induction l with
  | nil => exact .refl rfl
  | cons i l ih =>
    have p := isPath_curlPower (Coupon := Coupon) (e i)
    have q := isPath_curlsWord (Coupon := Coupon) e
    have h₁ := ((((wordIsotopic_comm (p (m' i)) (q m l) []).symm.cast
      (s' := e i :: l.map e) (t' := e i :: l.map e) (by simp) (by simp)).appendRight
      (u := e i :: l.map e) (v := (curlsWord e m' l).map (Slice.whisker · [e i] []))
      (by simpa using (q m' l).whisker [e i] []))).appendLeft
      (u := e i :: l.map e) (v := (curlPower (e i) (m i)).map (Slice.whisker · [] (l.map e)))
      (by simpa using (p (m i)).whisker [] (l.map e))
    have h₂ := (((wordIsotopic_curlPower_add (Coupon := Coupon) (e i) (m i) (m' i)).whisker []
      (l.map e)).cast (s' := e i :: l.map e) (t' := e i :: l.map e) (by simp) (by simp)).append
      ((ih.whisker [e i] []).cast (s' := e i :: l.map e) (t' := e i :: l.map e)
        (by simp) (by simp))
    simp only [curlsWord, Pi.add_apply, List.map_append, List.map_cons,
      List.append_assoc, List.nil_append,
      List.append_nil] at h₁ h₂ ⊢
    exact h₁.trans h₂

/-- Curls slide along a strand that is pulled to the left. -/
theorem wordIsotopic_curlsWord_pullWord (over : ι → ι → Bool) (m : ι → ℤ) (a : ι) (A : List ι) :
    WordIsotopic (Coupon := Coupon) (A.map e ++ [e a]) (e a :: A.map e)
      (curlsWord e m (A ++ [a]) ++ pullWord e over a A)
      (pullWord e over a A ++ curlsWord e m (a :: A)) := by
  induction A with
  | nil => exact .of_eq (by simpa [pullWord] using isPath_curlsWord e m [a]) (by simp [pullWord])
  | cons x A ih =>
    have hx := isPath_curlPower (Coupon := Coupon) (e x) (m x)
    have ha := isPath_curlPower (Coupon := Coupon) (e a) (m a)
    have hA := isPath_curlsWord (Coupon := Coupon) e m A
    have hp := isPath_pullWord (Coupon := Coupon) e over a A
    have hcr : IsPath (Coupon := Coupon) (e x :: e a :: A.map e)
        [⟨[], .crossing (e x) (e a) (over x a), A.map e⟩] (e a :: e x :: A.map e) := by
      simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
    have hcr' : IsPath (Coupon := Coupon) [e x, e a]
        [⟨[], .crossing (e x) (e a) (over x a), []⟩] [e a, e x] := by
      simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
    have hxw : IsPath (Coupon := Coupon) (e x :: (A.map e ++ [e a]))
        ((curlPower (e x) (m x)).map (Slice.whisker · [] (A.map e ++ [e a])))
        (e x :: (A.map e ++ [e a])) := by
      simpa using hx.whisker [] (A.map e ++ [e a])
    have hpw : IsPath (Coupon := Coupon) (e x :: (A.map e ++ [e a]))
        ((pullWord e over a A).map (Slice.whisker · [e x] [])) (e x :: e a :: A.map e) := by
      simpa using hp.whisker [e x] []
    have hPa : IsPath (Coupon := Coupon) (e x :: e a :: A.map e)
        ((curlPower (e a) (m a)).map (Slice.whisker · [e x] (A.map e)))
        (e x :: e a :: A.map e) := by
      simpa using ha.whisker [e x] (A.map e)
    have hAw : IsPath (Coupon := Coupon) (e a :: e x :: A.map e)
        ((curlsWord e m A).map (Slice.whisker · [e a, e x] [])) (e a :: e x :: A.map e) := by
      simpa using hA.whisker [e a, e x] []
    have hPx : IsPath (Coupon := Coupon) (e x :: e a :: A.map e)
        ((curlPower (e x) (m x)).map (Slice.whisker · [] (e a :: A.map e)))
        (e x :: e a :: A.map e) := by
      simpa using hx.whisker [] (e a :: A.map e)
    have h₁ := (((ih.whisker [e x] []).cast (s' := e x :: (A.map e ++ [e a]))
      (t' := e x :: e a :: A.map e) (by simp) (by simp)).appendLeft hxw).appendRight hcr
    have h₂ := (((wordIsotopic_comm hcr' hA []).symm.cast (s' := e x :: e a :: A.map e)
      (t' := e a :: e x :: A.map e) (by simp) (by simp)).appendLeft
        ((hxw.append hpw).append hPa))
    have h₃ := (((wordIsotopic_comm hx hp []).cast (s' := e x :: (A.map e ++ [e a]))
      (t' := e x :: e a :: A.map e) (by simp) (by simp)).appendRight
        (hPa.append (hcr.append hAw)))
    have c₁ := (wordIsotopic_braidWord_natural_right (Coupon := Coupon) (over x a) [e x] ha).whisker
      [] (A.map e)
    have c₂ := (wordIsotopic_braidWord_natural_left (Coupon := Coupon) (over x a) [e a] hx).whisker
      [] (A.map e)
    simp only [braidWord, passRight, List.map_append, List.map_cons, List.map_nil,
      map_whisker_map_whisker, whisker_mk, List.cons_append, List.nil_append,
      List.append_nil] at c₁ c₂
    have h₄ := ((c₁.cast (s' := e x :: e a :: A.map e) (t' := e a :: e x :: A.map e) rfl rfl
      ).appendLeft (hpw.append hPx)).appendRight hAw
    have hPa' : IsPath (Coupon := Coupon) (e a :: e x :: A.map e)
        ((curlPower (e a) (m a)).map (Slice.whisker · [] (e x :: A.map e)))
        (e a :: e x :: A.map e) := by
      simpa using ha.whisker [] (e x :: A.map e)
    have h₅ := ((c₂.cast (s' := e x :: e a :: A.map e) (t' := e a :: e x :: A.map e) rfl rfl
      ).appendLeft hpw).appendRight (hPa'.append hAw)
    have h₆ := ((((wordIsotopic_comm ha hx []).whisker [] (A.map e)).symm.cast
      (s' := e a :: e x :: A.map e) (t' := e a :: e x :: A.map e) (by simp) (by simp)).appendLeft
      (hpw.append hcr)).appendRight hAw
    simp only [curlsWord_append, curlsWord, pullWord, List.map_append, List.map_cons, List.map_nil,
      map_whisker_map_whisker, whisker_mk, List.append_assoc, List.cons_append, List.nil_append,
      List.append_nil] at h₁ h₂ h₃ h₄ h₅ h₆ ⊢
    exact h₁.trans (h₂.trans (h₃.trans (h₄.trans (h₅.trans h₆))))

/-- Curls slide through a layered word. -/
theorem wordIsotopic_curlsWord_layeredWord [DecidableEq ι] (over : ι → ι → Bool) (m : ι → ℤ)
    {l n : List ι} (hp : l.Perm n) :
    WordIsotopic (Coupon := Coupon) (l.map e) (n.map e)
      (curlsWord e m l ++ layeredWord e over l n)
      (layeredWord e over l n ++ curlsWord e m n) := by
  induction n generalizing l with
  | nil =>
    obtain rfl : l = [] := hp.eq_nil
    simpa [curlsWord] using WordIsotopic.refl (Coupon := Coupon) (s := []) (t := []) (w := []) rfl
  | cons a n ih =>
    obtain ⟨A, B, ha, rfl, -⟩ := List.exists_erase_eq (hp.symm.subset List.mem_cons_self)
    have hp' : (A ++ B).Perm n := (List.perm_middle.symm.trans hp).cons_inv
    have hpull := isPath_pullWord (Coupon := Coupon) e over a A
    have hB := isPath_curlsWord (Coupon := Coupon) e m B
    have hA := isPath_curlsWord (Coupon := Coupon) e m (A ++ [a])
    have hL := isPath_layeredWord (Coupon := Coupon) e over hp'
    have hrest : IsPath (Coupon := Coupon) (e a :: (A ++ B).map e)
        ((layeredWord e over (A ++ B) n).map (Slice.whisker · [e a] [])) (e a :: n.map e) := by
      simpa using hL.whisker [e a] []
    have hBw : IsPath (Coupon := Coupon) (e a :: (A ++ B).map e)
        ((curlsWord e m B).map (Slice.whisker · (e a :: A.map e) [])) (e a :: (A ++ B).map e) := by
      simpa using hB.whisker (e a :: A.map e) []
    have h₁ := ((((wordIsotopic_comm hpull hB []).symm.cast
      (s' := (A ++ a :: B).map e) (t' := e a :: (A ++ B).map e) (by simp) (by simp)).appendRight
      hrest).appendLeft (u := (A ++ a :: B).map e)
      (v := (curlsWord e m (A ++ [a])).map (Slice.whisker · [] (B.map e)))
      (by simpa using hA.whisker [] (B.map e)))
    have h₂ := (((wordIsotopic_curlsWord_pullWord (Coupon := Coupon) e over m a A).whisker []
      (B.map e)).cast (s' := (A ++ a :: B).map e) (t' := e a :: (A ++ B).map e)
      (by simp) (by simp)).appendRight (hBw.append hrest)
    have hpw : IsPath (Coupon := Coupon) ((A ++ a :: B).map e)
        ((pullWord e over a A).map (Slice.whisker · [] (B.map e))) (e a :: (A ++ B).map e) := by
      simpa using hpull.whisker [] (B.map e)
    have hPa : IsPath (Coupon := Coupon) (e a :: (A ++ B).map e)
        ((curlPower (e a) (m a)).map (Slice.whisker · [] ((A ++ B).map e)))
        (e a :: (A ++ B).map e) := by
      simpa using (isPath_curlPower (e a) (m a)).whisker [] ((A ++ B).map e)
    have h₃ := (((ih hp').whisker [e a] []).cast (s' := e a :: (A ++ B).map e)
      (t' := e a :: n.map e) (by simp) (by simp)).appendLeft (hpw.append hPa)
    have h₄ := ((((wordIsotopic_comm (isPath_curlPower (e a) (m a)) hL []).cast
      (s' := e a :: (A ++ B).map e) (t' := e a :: n.map e) (by simp) (by simp)).appendRight
      (u := e a :: n.map e) (v := (curlsWord e m n).map (Slice.whisker · [e a] []))
      (by simpa using (isPath_curlsWord e m n).whisker [e a] [])).appendLeft hpw)
    rw [layeredWord_split e over ha]
    simp only [curlsWord_append, curlsWord, List.map_append, List.map_cons, List.map_nil,
      map_whisker_map_whisker, List.append_assoc, List.cons_append, List.nil_append,
      List.append_nil] at h₁ h₂ h₃ h₄ ⊢
    exact h₁.trans (h₂.trans (h₃.trans h₄))

end Curls

section Block

/-- A bundle pulled to the left across the strands `A`, a strand `x` of them being on top of all
of it when `o x` holds. -/
def pullBlock (o : ι → Bool) (s : List (TangleEnd κ)) : List ι → List (Slice κ Coupon)
  | [] => []
  | x :: A => (pullBlock o s A).map (Slice.whisker · [e x] []) ++
      (braidWord (o x) [e x] s).map (Slice.whisker · [] (A.map e))

/-- A bundle pushed back to the right across the strands `A`, which stay on their sides of it. -/
def pushBlock (o : ι → Bool) (s : List (TangleEnd κ)) : List ι → List (Slice κ Coupon)
  | [] => []
  | x :: A => (braidWord (!o x) s [e x]).map (Slice.whisker · [] (A.map e)) ++
      (pushBlock o s A).map (Slice.whisker · [e x] [])

theorem isPath_pullBlock (o : ι → Bool) (s : List (TangleEnd κ)) (A : List ι) :
    IsPath (Coupon := Coupon) (A.map e ++ s) (pullBlock e o s A) (s ++ A.map e) := by
  induction A with
  | nil => simp [pullBlock, IsPath]
  | cons x A ih =>
    refine IsPath.append (t := e x :: (s ++ A.map e)) ?_ ?_
    · simpa using ih.whisker [e x] []
    · simpa using (isPath_braidWord (o x) [e x] s).whisker [] (A.map e)

theorem isPath_pushBlock (o : ι → Bool) (s : List (TangleEnd κ)) (A : List ι) :
    IsPath (Coupon := Coupon) (s ++ A.map e) (pushBlock e o s A) (A.map e ++ s) := by
  induction A with
  | nil => simp [pushBlock, IsPath]
  | cons x A ih =>
    refine IsPath.append (t := e x :: (s ++ A.map e)) ?_ ?_
    · simpa using (isPath_braidWord (!o x) s [e x]).whisker [] (A.map e)
    · simpa using ih.whisker [e x] []

theorem wordIsotopic_pullBlock_pushBlock (o : ι → Bool) (s : List (TangleEnd κ)) (A : List ι) :
    WordIsotopic (Coupon := Coupon) (A.map e ++ s) (A.map e ++ s)
      (pullBlock e o s A ++ pushBlock e o s A) [] := by
  induction A with
  | nil => exact .of_eq (by simp [pullBlock, pushBlock, IsPath]) rfl
  | cons x A ih =>
    have hl : IsPath (Coupon := Coupon) (e x :: (A.map e ++ s))
        ((pullBlock e o s A).map (Slice.whisker · [e x] [])) (e x :: (s ++ A.map e)) := by
      simpa using (isPath_pullBlock e o s A).whisker [e x] []
    have hr : IsPath (Coupon := Coupon) (e x :: (s ++ A.map e))
        ((pushBlock e o s A).map (Slice.whisker · [e x] [])) (e x :: (A.map e ++ s)) := by
      simpa using (isPath_pushBlock e o s A).whisker [e x] []
    have h₁ := ((((wordIsotopic_braidWord_back (Coupon := Coupon) (o x) [e x] s).whisker []
      (A.map e)).cast (s' := e x :: (s ++ A.map e)) (t' := e x :: (s ++ A.map e))
      (by simp) (by simp)).appendRight hr).appendLeft hl
    have h₂ := (ih.whisker [e x] []).cast (s' := e x :: (A.map e ++ s))
      (t' := e x :: (A.map e ++ s)) (by simp) (by simp)
    simp only [pullBlock, pushBlock, List.map_append, List.map_cons, List.map_nil,
      List.append_assoc, List.cons_append, List.nil_append] at h₁ h₂ ⊢
    exact h₁.trans h₂

/-- A word slides along its bundle pulled to the left. -/
theorem wordIsotopic_pullBlock_natural (o : ι → Bool) {s t : List (TangleEnd κ)}
    {v : List (Slice κ Coupon)} (hv : IsPath s v t) (A : List ι) :
    WordIsotopic (A.map e ++ s) (t ++ A.map e)
      (v.map (Slice.whisker · (A.map e) []) ++ pullBlock e o t A)
      (pullBlock e o s A ++ v.map (Slice.whisker · [] (A.map e))) := by
  induction A with
  | nil => exact .of_eq (by simpa [pullBlock] using hv) (by simp [pullBlock])
  | cons x A ih =>
    have hr : IsPath (Coupon := Coupon) (e x :: (t ++ A.map e))
        ((braidWord (o x) [e x] t).map (Slice.whisker · [] (A.map e)))
        (t ++ e x :: A.map e) := by
      simpa using (isPath_braidWord (o x) [e x] t).whisker [] (A.map e)
    have hl : IsPath (Coupon := Coupon) (e x :: (A.map e ++ s))
        ((pullBlock e o s A).map (Slice.whisker · [e x] [])) (e x :: (s ++ A.map e)) := by
      simpa using (isPath_pullBlock e o s A).whisker [e x] []
    have h₁ := ((ih.whisker [e x] []).cast (s' := e x :: (A.map e ++ s))
      (t' := e x :: (t ++ A.map e)) (by simp) (by simp)).appendRight hr
    have h₂ := (((wordIsotopic_braidWord_natural_right (o x) [e x] hv).whisker [] (A.map e)).cast
      (s' := e x :: (s ++ A.map e)) (t' := t ++ e x :: A.map e) (by simp) (by simp)).appendLeft hl
    simp only [pullBlock, List.map_append, List.map_cons,
      map_whisker_map_whisker, List.append_assoc, List.cons_append, List.nil_append,
      List.append_nil] at h₁ h₂ ⊢
    exact h₁.trans h₂

/-- A word slides along its bundle pushed to the right. -/
theorem wordIsotopic_pushBlock_natural (o : ι → Bool) {s t : List (TangleEnd κ)}
    {v : List (Slice κ Coupon)} (hv : IsPath s v t) (A : List ι) :
    WordIsotopic (s ++ A.map e) (A.map e ++ t)
      (v.map (Slice.whisker · [] (A.map e)) ++ pushBlock e o t A)
      (pushBlock e o s A ++ v.map (Slice.whisker · (A.map e) [])) := by
  induction A with
  | nil => exact .of_eq (by simpa [pushBlock] using hv) (by simp [pushBlock])
  | cons x A ih =>
    have hl : IsPath (Coupon := Coupon) (s ++ e x :: A.map e)
        ((braidWord (!o x) s [e x]).map (Slice.whisker · [] (A.map e)))
        (e x :: (s ++ A.map e)) := by
      simpa using (isPath_braidWord (!o x) s [e x]).whisker [] (A.map e)
    have hr : IsPath (Coupon := Coupon) (e x :: (t ++ A.map e))
        ((pushBlock e o t A).map (Slice.whisker · [e x] [])) (e x :: (A.map e ++ t)) := by
      simpa using (isPath_pushBlock e o t A).whisker [e x] []
    have h₁ := (((wordIsotopic_braidWord_natural_left (!o x) [e x] hv).whisker [] (A.map e)).cast
      (s' := s ++ e x :: A.map e) (t' := e x :: (t ++ A.map e)) (by simp) (by simp)).appendRight hr
    have h₂ := ((ih.whisker [e x] []).cast (s' := e x :: (s ++ A.map e))
      (t' := e x :: (A.map e ++ t)) (by simp) (by simp)).appendLeft hl
    simp only [pushBlock, List.map_append, List.map_cons,
      map_whisker_map_whisker, List.append_assoc, List.cons_append, List.nil_append,
      List.append_nil] at h₁ h₂ ⊢
    exact h₁.trans h₂

theorem pullBlock_nil (o : ι → Bool) (A : List ι) :
    pullBlock (Coupon := Coupon) e o [] A = [] := by
  induction A with
  | nil => rfl
  | cons x A ih => simp [pullBlock, ih]

/-- A bundle is pulled to the left strand by strand. -/
theorem wordIsotopic_pullBlock_cons (o : ι → Bool) (b : TangleEnd κ) (s : List (TangleEnd κ))
    (A : List ι) :
    WordIsotopic (Coupon := Coupon) (A.map e ++ b :: s) (b :: (s ++ A.map e))
      (pullBlock e o (b :: s) A)
      ((pullBlock e o [b] A).map (Slice.whisker · [] s) ++
        (pullBlock e o s A).map (Slice.whisker · [b] [])) := by
  induction A with
  | nil => exact .of_eq (by simp [pullBlock, IsPath]) (by simp [pullBlock])
  | cons x A ih =>
    have hr : IsPath (Coupon := Coupon) (e x :: b :: (s ++ A.map e))
        ((braidWord (o x) [e x] (b :: s)).map (Slice.whisker · [] (A.map e)))
        (b :: (s ++ e x :: A.map e)) := by
      simpa using (isPath_braidWord (o x) [e x] (b :: s)).whisker [] (A.map e)
    have hl : IsPath (Coupon := Coupon) (e x :: (A.map e ++ b :: s))
        ((pullBlock e o [b] A).map (Slice.whisker · [e x] s)) (e x :: b :: (A.map e ++ s)) := by
      simpa using (isPath_pullBlock e o [b] A).whisker [e x] s
    have hx : IsPath (Coupon := Coupon) [e x, b] [⟨[], .crossing (e x) b (o x), []⟩] [b, e x] := by
      simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
    have hp : IsPath (Coupon := Coupon) (b :: e x :: (s ++ A.map e))
        ((passRight (e x) (o x) s).map (Slice.whisker · [b] (A.map e)))
        (b :: (s ++ e x :: A.map e)) := by
      simpa using (isPath_passRight (e x) (o x) s).whisker [b] (A.map e)
    have h₁ := ((ih.whisker [e x] []).cast (s' := e x :: (A.map e ++ b :: s))
      (t' := e x :: b :: (s ++ A.map e)) (by simp) (by simp)).appendRight hr
    have h₂ := ((((wordIsotopic_comm hx (isPath_pullBlock e o s A) []).symm.cast
      (s' := e x :: b :: (A.map e ++ s)) (t' := b :: e x :: (s ++ A.map e))
      (by simp) (by simp)).appendRight hp).appendLeft hl)
    simp only [pullBlock, braidWord, passRight, List.map_append, List.map_cons, List.map_nil,
      map_whisker_map_whisker, whisker_mk, List.append_assoc, List.cons_append, List.nil_append,
      List.append_nil] at h₁ h₂ ⊢
    exact h₁.trans h₂

variable [DecidableEq ι]

/-- The word of a bundle with the ends `s` between `A` and `C` that moves to its place between
`A'` and `C'`: pulled to the left, left alone, pushed to the right. -/
def blockWord (over : ι → ι → Bool) (o : ι → Bool) (A C A' C' : List ι)
    (s : List (TangleEnd κ)) : List (Slice κ Coupon) :=
  (pullBlock e o s A).map (Slice.whisker · [] (C.map e)) ++
    ((layeredWord e over (A ++ C) (A' ++ C')).map (Slice.whisker · s []) ++
      (pushBlock e o s A').map (Slice.whisker · [] (C'.map e)))

theorem isPath_blockWord (over : ι → ι → Bool) (o : ι → Bool) {A C A' C' : List ι}
    (hp : (A ++ C).Perm (A' ++ C')) (s : List (TangleEnd κ)) :
    IsPath (Coupon := Coupon) (A.map e ++ (s ++ C.map e)) (blockWord e over o A C A' C' s)
      (A'.map e ++ (s ++ C'.map e)) := by
  refine IsPath.append (t := s ++ (A ++ C).map e) ?_
    (IsPath.append (t := s ++ (A' ++ C').map e) ?_ ?_)
  · simpa using (isPath_pullBlock e o s A).whisker [] (C.map e)
  · simpa using (isPath_layeredWord e over hp).whisker s []
  · simpa using (isPath_pushBlock e o s A').whisker [] (C'.map e)

/-- Any word in the place of the bundle slides along it. -/
theorem wordIsotopic_blockWord_natural (over : ι → ι → Bool) (o : ι → Bool) {A C A' C' : List ι}
    (hp : (A ++ C).Perm (A' ++ C')) {s t : List (TangleEnd κ)} {v : List (Slice κ Coupon)}
    (hv : IsPath s v t) :
    WordIsotopic (A.map e ++ (s ++ C.map e)) (A'.map e ++ (t ++ C'.map e))
      (v.map (Slice.whisker · (A.map e) (C.map e)) ++ blockWord e over o A C A' C' t)
      (blockWord e over o A C A' C' s ++ v.map (Slice.whisker · (A'.map e) (C'.map e))) := by
  have hL := isPath_layeredWord (Coupon := Coupon) e over hp
  have hm : ∀ r, IsPath (Coupon := Coupon) (r ++ (A ++ C).map e)
      ((layeredWord e over (A ++ C) (A' ++ C')).map (Slice.whisker · r []))
      (r ++ (A' ++ C').map e) := fun r => by simpa using hL.whisker r []
  have hpush : IsPath (Coupon := Coupon) (t ++ (A' ++ C').map e)
      ((pushBlock e o t A').map (Slice.whisker · [] (C'.map e)))
      (A'.map e ++ (t ++ C'.map e)) := by
    simpa using (isPath_pushBlock e o t A').whisker [] (C'.map e)
  have hpull : IsPath (Coupon := Coupon) (A.map e ++ (s ++ C.map e))
      ((pullBlock e o s A).map (Slice.whisker · [] (C.map e))) (s ++ (A ++ C).map e) := by
    simpa using (isPath_pullBlock e o s A).whisker [] (C.map e)
  have h₁ := (((wordIsotopic_pullBlock_natural e o hv A).whisker [] (C.map e)).cast
    (s' := A.map e ++ (s ++ C.map e)) (t' := t ++ (A ++ C).map e)
    (by simp) (by simp)).appendRight ((hm t).append hpush)
  have h₂ := ((((wordIsotopic_comm hv hL []).cast
    (s' := s ++ (A ++ C).map e) (t' := t ++ (A' ++ C').map e) (by simp) (by simp)).appendRight
    hpush).appendLeft hpull)
  have h₃ := ((((wordIsotopic_pushBlock_natural e o hv A').whisker [] (C'.map e)).cast
    (s' := s ++ (A' ++ C').map e) (t' := A'.map e ++ (t ++ C'.map e))
    (by simp) (by simp)).appendLeft (hpull.append (hm s)))
  simp only [blockWord, List.map_append, map_whisker_map_whisker, List.append_assoc,
    List.nil_append, List.append_nil] at h₁ h₂ h₃ ⊢
  exact h₁.trans (h₂.trans h₃)

variable {α : Type w'} [LinearOrder α] (k : ι → α)

/-- Pulling neighbours one by one to the left is pulling their bundle. -/
private theorem wordIsotopic_layeredWord_pullBlock (o : ι → Bool) {A B C : List ι}
    (hd : (A ++ (B ++ C)).Nodup) (ho : ∀ x ∈ A, ∀ b ∈ B, decide (k b < k x) = o x) :
    WordIsotopic (Coupon := Coupon) ((A ++ (B ++ C)).map e) ((B ++ (A ++ C)).map e)
      (layeredWord e (fun i j => decide (k j < k i)) (A ++ (B ++ C)) (B ++ (A ++ C)))
      ((pullBlock e o (B.map e) A).map (Slice.whisker · [] (C.map e))) := by
  induction B with
  | nil => exact .of_eq (by simp [IsPath]) (by simp [pullBlock_nil])
  | cons b B ih =>
    have sub : (A ++ (B ++ C)).Sublist (A ++ (b :: B ++ C)) := by
      simp
    have hb : b ∉ A := fun h => by
      simpa using List.disjoint_of_nodup_append hd h
    have hsingle : pullBlock (Coupon := Coupon) e o [e b] A =
        pullWord e (fun i j => decide (k j < k i)) b A := by
      clear ih hd sub hb
      induction A with
      | nil => rfl
      | cons x A ihA =>
        simp [pullBlock, pullWord, ihA fun y hy => ho y (List.mem_cons_of_mem x hy), braidWord,
          passRight, whisker_mk, ho x List.mem_cons_self b List.mem_cons_self]
    have h₁ := (((ih (hd.sublist sub)
      fun x hx c hc => ho x hx c (List.mem_cons_of_mem b hc)).whisker [e b] []).cast
      (s' := e b :: (A ++ (B ++ C)).map e) (t' := (b :: B ++ (A ++ C)).map e)
      (by simp) (by simp)).appendLeft (u := (A ++ (b :: B ++ C)).map e)
      (v := (pullWord e (fun i j => decide (k j < k i)) b A).map
        (Slice.whisker · [] ((B ++ C).map e)))
      (by simpa using (isPath_pullWord e _ b A).whisker [] ((B ++ C).map e))
    have h₂ := (((wordIsotopic_pullBlock_cons (Coupon := Coupon) e o (e b) (B.map e) A).whisker []
      (C.map e)).cast (s' := (A ++ (b :: B ++ C)).map e) (t' := (b :: B ++ (A ++ C)).map e)
      (by simp) (by simp)).symm
    simp only [List.cons_append] at h₁ h₂ ⊢
    rw [layeredWord_split e _ hb]
    simp only [hsingle, List.map_append, List.map_cons, map_whisker_map_whisker,
      List.nil_append, List.append_nil] at h₁ h₂ ⊢
    exact h₁.trans h₂

/-- A block of neighbours, all on one side of each other strand and keeping their order, crosses as
one bundle. -/
theorem wordIsotopic_layeredWord_block (o : ι → Bool) {A B C A' C' : List ι}
    (hp : (A ++ C).Perm (A' ++ C')) (hd : (A ++ (B ++ C)).Nodup)
    (hk : Set.InjOn k {i | i ∈ A ++ (B ++ C)})
    (ho : ∀ x ∈ A ++ C, ∀ b ∈ B, decide (k b < k x) = o x) :
    WordIsotopic (Coupon := Coupon) ((A ++ (B ++ C)).map e) ((A' ++ (B ++ C')).map e)
      (layeredWord e (fun i j => decide (k j < k i)) (A ++ (B ++ C)) (A' ++ (B ++ C')))
      (blockWord e (fun i j => decide (k j < k i)) o A C A' C' (B.map e)) := by
  set over : ι → ι → Bool := fun i j => decide (k j < k i) with hover
  set l := A ++ (B ++ C)
  set p := B ++ (A ++ C)
  set q := B ++ (A' ++ C')
  set n := A' ++ (B ++ C')
  have hlp : l.Perm p := (List.perm_append_comm_assoc A B C)
  have hpq : p.Perm q := hp.append_left B
  have hqn : q.Perm n := List.perm_append_comm_assoc B A' C'
  have hdq : n.Nodup := ((hlp.trans (hpq.trans hqn)).nodup_iff).1 hd
  have hkq : Set.InjOn k {i | i ∈ n} :=
    hk.mono fun _ hi => (hlp.trans (hpq.trans hqn)).symm.subset hi
  have e₁ := (wordIsotopic_layeredWord_comp (Coupon := Coupon) e k hlp (hpq.trans hqn) hd hk).symm
  have e₂ := ((wordIsotopic_layeredWord_comp (Coupon := Coupon) e k hpq hqn
    (hlp.nodup_iff.1 hd) (hk.mono fun _ hi => hlp.symm.subset hi)).symm).appendLeft
    (isPath_layeredWord e over hlp)
  have first := wordIsotopic_layeredWord_pullBlock (Coupon := Coupon) e k o (C := C) hd
    fun x hx => ho x (List.mem_append_left C hx)
  have middle : layeredWord (Coupon := Coupon) e over p q =
      (layeredWord e over (A ++ C) (A' ++ C')).map (Slice.whisker · (B.map e) []) :=
    layeredWord_append_left e over B _ _
  have hpull' := wordIsotopic_layeredWord_pullBlock (Coupon := Coupon) e k o (C := C') hdq
    fun x hx => ho x (hp.symm.subset (List.mem_append_left C' hx))
  -- the last factor is inverse to a bundle pulled to the left
  have last : WordIsotopic (Coupon := Coupon) (q.map e) (n.map e) (layeredWord e over q n)
      ((pushBlock e o (B.map e) A').map (Slice.whisker · [] (C'.map e))) := by
    have hpush : IsPath (Coupon := Coupon) (q.map e)
        ((pushBlock e o (B.map e) A').map (Slice.whisker · [] (C'.map e))) (n.map e) := by
      simpa [q, n] using (isPath_pushBlock e o (B.map e) A').whisker [] (C'.map e)
    have a₁ := (((wordIsotopic_pullBlock_pushBlock (Coupon := Coupon) e o (B.map e) A').whisker []
      (C'.map e)).cast (s' := n.map e) (t' := n.map e) (by simp [n]) (by simp [n])).symm.appendLeft
      (isPath_layeredWord e over hqn)
    have a₂ := (hpull'.symm.appendRight hpush).appendLeft (isPath_layeredWord e over hqn)
    have a₃ := (wordIsotopic_layeredWord_comp (Coupon := Coupon) e k hqn hqn.symm
      (hqn.nodup_iff.2 hdq) (hkq.mono fun _ hi => hqn.subset hi)).appendRight hpush
    simp only [← hover, List.map_append, List.map_nil,
      List.append_assoc, List.nil_append, List.append_nil, layeredWord_self, q, n] at a₁ a₂ a₃ ⊢
    exact a₁.trans (a₂.trans a₃)
  refine e₁.trans (e₂.trans ?_)
  have hfirst := first.append ((WordIsotopic.of_eq (isPath_layeredWord e over hpq) middle).append
    last)
  simpa [blockWord, List.append_assoc, l, p, q, n, hover] using hfirst

end Block

end Canon.Skein.RibbonLevel

end
