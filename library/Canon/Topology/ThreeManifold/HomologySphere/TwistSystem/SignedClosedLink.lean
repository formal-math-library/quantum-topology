import Canon.Topology.ThreeManifold.HomologySphere.TwistSystem.SignedRows

noncomputable section

namespace BottomTangleDiagram

open FundamentalTangle

variable {n : ℕ}

/-- The rows of a curl of sign `ε` on strand `p` of width `w`, as rows of fundamental tangles. -/
def curlTangles (w p : ℕ) (ε : ℤˣ) : List (List FundamentalTangle) :=
  [List.replicate p .vertical ++ [.vertical, .localMax] ++ List.replicate (w - p - 1) .vertical,
    List.replicate p .vertical ++ [FundamentalTangle.cross (decide (ε = 1)), .vertical] ++
      List.replicate (w - p - 1) .vertical,
    List.replicate p .vertical ++ [.vertical, .localMin] ++ List.replicate (w - p - 1) .vertical]

/-- The curls of sign `ε` on the endpoints `2i`, as rows of fundamental tangles. -/
def curlsTangles (n : ℕ) (ε : Fin n → ℤˣ) : List (List FundamentalTangle) :=
  ((List.finRange n).map fun i : Fin n => curlTangles (2 * n) (2 * (i : ℕ)) (ε i)).flatten

/-- The curls, read as diagram pieces, are the curl rows of fundamental tangles. -/
theorem curls_eq (ε : Fin n → ℤˣ) :
    DiagramPiece.curls n ε = (curlsTangles n ε).map (List.map Sum.inl) := by
  simp [DiagramPiece.curls, curlsTangles, DiagramPiece.curlRows, curlTangles,
    DiagramPiece.whisker, List.map_flatten, Function.comp_def]

/-- The rows of `D` followed by the curls of sign `ε`. -/
def signedRows (D : BottomTangleDiagram n) (ε : Fin n → ℤˣ) : List (List FundamentalTangle) :=
  D.rows ++ curlsTangles n ε

/-- Stacking two compositions of widths, the second from `x` to `x`. -/
theorem widths_append {a b c d : List ℕ} {x : ℕ} (h : a ++ [x] = 0 :: b)
    (h' : c ++ [x] = x :: d) : (a ++ c) ++ [x] = 0 :: (b ++ d) := by
  rw [List.append_assoc, h', ← List.singleton_append, ← List.append_assoc, h]
  rfl

/-- A curl on strand `p < w` goes from width `w` to width `w`. -/
theorem curlTangles_widths (w p : ℕ) (hp : p < w) (ε : ℤˣ) :
    (curlTangles w p ε).map (fun r => (r.map fun t => t.arity.1).sum) ++ [w] =
      w :: (curlTangles w p ε).map fun r => (r.map fun t => t.arity.2).sum := by
  have hc : (FundamentalTangle.cross (decide (ε = 1))).arity = (2, 2) := by
    unfold FundamentalTangle.cross
    split_ifs <;> rfl
  simp only [curlTangles, List.map_cons, List.map_nil, List.map_append, List.map_replicate,
    List.sum_append, List.sum_cons, List.sum_nil, List.sum_replicate, hc]
  simp [FundamentalTangle.arity]
  omega

/-- The curls go from width `2n` to width `2n`. -/
theorem curlsTangles_widths (ε : Fin n → ℤˣ) :
    (curlsTangles n ε).map (fun r => (r.map fun t => t.arity.1).sum) ++ [2 * n] =
      2 * n :: (curlsTangles n ε).map fun r => (r.map fun t => t.arity.2).sum := by
  unfold curlsTangles
  induction (List.finRange n) with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.flatten_cons, List.map_append, List.map_append]
    have h1 := curlTangles_widths (2 * n) (2 * (i : ℕ)) (by omega) (ε i)
    rw [List.append_assoc, ih, ← List.singleton_append, ← List.append_assoc, h1]
    rfl

/-- The rows of `D` followed by the curls compose from width `0` to width `2n`. -/
theorem signedRows_widths (D : BottomTangleDiagram n) (ε : Fin n → ℤˣ) :
    (D.signedRows ε).map (fun r => (r.map fun t => t.arity.1).sum) ++ [2 * n] =
      0 :: (D.signedRows ε).map fun r => (r.map fun t => t.arity.2).sum := by
  simp only [signedRows, List.map_append]
  exact widths_append D.widths (curlsTangles_widths ε)

/-- The strings of `D` followed by the curls end where they began: string `2i + 1` at `2i`. -/
def SignedEnds (D : BottomTangleDiagram n) (ε : Fin n → ℤˣ) : Prop :=
  ∀ i : Fin n, (traceComponent (D.signedRows ε) i).2 = some (2 * (i : ℕ))

/-- The strings of `D` followed by the curls meet, together, every label of those rows once. -/
def SignedCovers (D : BottomTangleDiagram n) (ε : Fin n → ℤˣ) : Prop :=
  (List.ofFn fun i : Fin n => (traceComponent (D.signedRows ε) i).1.length).sum =
    ((D.signedRows ε).flatten.map
      fun t => if t = .vertical then 0 else (t.arity.1 + t.arity.2) / 2).sum

/-- `D` followed by the curls of sign `ε`, as a bottom tangle diagram, given its strings. -/
def withCurls (D : BottomTangleDiagram n) (ε : Fin n → ℤˣ) (he : D.SignedEnds ε)
    (hc : D.SignedCovers ε) : BottomTangleDiagram n where
  rows := D.signedRows ε
  widths := D.signedRows_widths ε
  ends := he
  covers := hc

/-- A string that ends keeps its labels and its end with more fuel. -/
theorem traceString_mono (ls : List (List FundamentalTangle)) :
    ∀ (f f' ℓ p : ℕ) (d : Bool), f ≤ f' → (traceString ls f ℓ p d).2.isSome →
      traceString ls f' ℓ p d = traceString ls f ℓ p d
  | 0, _, _, _, _, _, h => by simp [traceString] at h
  | f + 1, f', ℓ, p, d, hf, h => by
    obtain ⟨f', rfl⟩ : ∃ g, f' = g + 1 := ⟨f' - 1, by omega⟩
    rcases d with _ | _
    · by_cases hl : ℓ = ls.length
      · simp [traceString, hl]
      · rcases hloc : locate (ls.getD ℓ []) p false 0 0 0 with _ | ⟨j, t, e, o₁, o₂⟩
        · simp only [traceString, hl, hloc, if_false]
        · cases t <;> simp only [traceString, hl, hloc, if_false, Prod.map_snd, id] at h ⊢ <;>
            rw [traceString_mono ls f f' _ _ _ (by omega) h]
    · rcases ℓ with _ | ℓ
      · simp [traceString]
      · rcases hloc : locate (ls.getD ℓ []) p true 0 0 0 with _ | ⟨j, t, e, o₁, o₂⟩
        · simp only [traceString, hloc]
        · cases t <;> simp only [traceString, hloc, Prod.map_snd, id] at h ⊢ <;>
            rw [traceString_mono ls f f' _ _ _ (by omega) h]

/-- A string inside the upper rows `ls` of `ls ++ C` that leaves them at the bottom position `q`
goes on as the string from there. -/
theorem traceString_append (ls C : List (List FundamentalTangle)) :
    ∀ (f ℓ p : ℕ) (d : Bool), ℓ ≤ ls.length → ∀ q, (traceString ls f ℓ p d).2 = some q →
      ∀ g, (traceString (ls ++ C) g ls.length q false).2.isSome →
        traceString (ls ++ C) (f + g) ℓ p d =
          Prod.map ((traceString ls f ℓ p d).1 ++ ·) id (traceString (ls ++ C) g ls.length q false)
  | 0, _, _, _, _, _, h, _, _ => by simp [traceString] at h
  | f + 1, ℓ, p, d, hℓ, q, h, g, hg => by
    rw [show f + 1 + g = f + g + 1 by omega]
    rcases d with _ | _
    · by_cases hl : ℓ = ls.length
      · subst hl
        have hq : p = q := by simpa [traceString] using h
        subst hq
        rw [traceString_mono (ls ++ C) g (f + g + 1) _ _ _ (by omega) hg]
        simp only [traceString, if_true, List.nil_append]
        rcases traceString (ls ++ C) g ls.length p false with ⟨_, _⟩
        rfl
      · have hlt : ℓ < ls.length := lt_of_le_of_ne hℓ hl
        have hl' : ℓ ≠ (ls ++ C).length := by simp; omega
        have hget : (ls ++ C).getD ℓ [] = ls.getD ℓ [] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
        have htake : (ls ++ C).take ℓ = ls.take ℓ := List.take_append_of_le_length hlt.le
        rcases hloc : locate (ls.getD ℓ []) p false 0 0 0 with _ | ⟨j, t, e, o₁, o₂⟩
        · simp only [traceString, hl, hloc, if_false] at h
          simp at h
        · cases t <;> simp only [traceString, hl, hl', hget, htake, hloc, if_false, Prod.map_snd,
            Prod.map_fst, id] at h ⊢ <;>
            rw [traceString_append ls C f _ _ _ (by omega) q h g hg] <;>
            rcases traceString (ls ++ C) g ls.length q false with ⟨_, _⟩ <;> rfl
    · rcases ℓ with _ | ℓ
      · simp [traceString] at h
      · have hlt : ℓ < ls.length := by omega
        have hget : (ls ++ C).getD ℓ [] = ls.getD ℓ [] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
        have htake : (ls ++ C).take ℓ = ls.take ℓ := List.take_append_of_le_length hlt.le
        rcases hloc : locate (ls.getD ℓ []) p true 0 0 0 with _ | ⟨j, t, e, o₁, o₂⟩
        · simp only [traceString, hloc] at h
          simp at h
        · cases t <;> simp only [traceString, hget, htake, hloc, Prod.map_snd, Prod.map_fst,
            id] at h ⊢ <;>
            rw [traceString_append ls C f _ _ _ (by omega) q h g hg] <;>
            rcases traceString (ls ++ C) g ls.length q false with ⟨_, _⟩ <;> rfl

/-- Entry `3j + r` of blocks of three, stacked, is entry `r` of block `j`. -/
theorem getElem?_flatten_three {α β : Type*} (g : α → List β) (hg : ∀ a, (g a).length = 3) :
    ∀ (L : List α) (j r : ℕ) (hj : j < L.length), r < 3 →
      (L.map g).flatten[3 * j + r]? = (g L[j])[r]?
  | [], _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | a :: L, 0, r, _, hr => by
    rw [List.map_cons, List.flatten_cons, List.getElem?_append_left (by rw [hg]; omega)]
    simp
  | a :: L, j + 1, r, hj, hr => by
    rw [List.map_cons, List.flatten_cons, List.getElem?_append_right (by rw [hg]; omega), hg,
      show 3 * (j + 1) + r - 3 = 3 * j + r by omega,
      getElem?_flatten_three g hg L j r (by simpa using hj) hr]
    simp

/-- A curl has three rows. -/
theorem curlTangles_length (w p : ℕ) (ε : ℤˣ) : (curlTangles w p ε).length = 3 := rfl

/-- Row `len + 3j + r` of `D` with the curls is row `r` of the curl on `2j`. -/
theorem signedRows_getD (D : BottomTangleDiagram n) (ε : Fin n → ℤˣ) (j : Fin n) (r : ℕ)
    (hr : r < 3) : (D.signedRows ε).getD (D.rows.length + 3 * (j : ℕ) + r) [] =
      (curlTangles (2 * n) (2 * (j : ℕ)) (ε j)).getD r [] := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, signedRows,
    List.getElem?_append_right (by omega), Nat.add_assoc, Nat.add_sub_cancel_left, curlsTangles,
    getElem?_flatten_three (fun i : Fin n => curlTangles (2 * n) (2 * (i : ℕ)) (ε i))
      (fun _ => rfl) _ _ _ (by simp) hr]
  simp

/-- `D` with the curls has `3n` more rows than `D`. -/
theorem signedRows_length (D : BottomTangleDiagram n) (ε : Fin n → ℤˣ) :
    (D.signedRows ε).length = D.rows.length + 3 * n := by
  have h3 : (List.length ∘ fun i : Fin n => curlTangles (2 * n) (2 * (i : ℕ)) (ε i)) =
      fun _ => 3 := funext fun _ => rfl
  simp only [signedRows, List.length_append, curlsTangles, List.length_flatten, List.map_map, h3,
    List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]
  ring

/-- Past `a` vertical lines, a row is read on from position `p - a`. -/
theorem locate_replicate_append (a : ℕ) (r : List FundamentalTangle) (p : ℕ) (b : Bool)
    (j o₁ o₂ : ℕ) : locate (List.replicate a .vertical ++ r) p b j o₁ o₂ =
      if p < a then some (j + p, .vertical, 0, o₁ + p, o₂ + p)
      else locate r (p - a) b (j + a) (o₁ + a) (o₂ + a) := by
  induction a generalizing p j o₁ o₂ with
  | zero => simp
  | succ a ih =>
    rcases p with _ | p
    · cases b <;> simp [List.replicate_succ, locate, FundamentalTangle.arity]
    · simp only [List.replicate_succ, List.cons_append, locate, FundamentalTangle.arity,
        ite_self, show ¬ (p + 1 < 1) by omega, if_false, Nat.add_sub_cancel, ih]
      by_cases hp : p < a
      · rw [if_pos hp, if_pos (by omega)]
        simp only [Option.some.injEq, Prod.mk.injEq, true_and]
        omega
      · rw [if_neg hp, if_neg (by omega)]
        congr 1 <;> omega

/-- In a row `a` lines, `x`, `y`, `c` lines: a position among the left lines. -/
theorem locate_whisker_left (a c : ℕ) (x y : FundamentalTangle) (p : ℕ) (b : Bool) (hp : p < a) :
    locate (List.replicate a .vertical ++ [x, y] ++ List.replicate c .vertical) p b 0 0 0 =
      some (p, .vertical, 0, p, p) := by
  rw [List.append_assoc, locate_replicate_append, if_pos hp]
  simp

/-- In a row `a` lines, `x`, `y`, `c` lines: a position on `x`. -/
theorem locate_whisker_fst (a c : ℕ) (x y : FundamentalTangle) (p : ℕ) (b : Bool) (hp : a ≤ p)
    (hp' : p < a + (if b then x.arity.2 else x.arity.1)) :
    locate (List.replicate a .vertical ++ [x, y] ++ List.replicate c .vertical) p b 0 0 0 =
      some (a, x, p - a, a, a) := by
  rw [List.append_assoc, locate_replicate_append, if_neg (by omega)]
  simp only [List.cons_append, List.nil_append, locate, Nat.zero_add]
  rw [if_pos (by omega)]

/-- In a row `a` lines, `x`, `y`, `c` lines: a position on `y`. -/
theorem locate_whisker_snd (a c : ℕ) (x y : FundamentalTangle) (p : ℕ) (b : Bool)
    (hp : a + (if b then x.arity.2 else x.arity.1) ≤ p)
    (hp' : p < a + (if b then x.arity.2 else x.arity.1) + (if b then y.arity.2 else y.arity.1)) :
    locate (List.replicate a .vertical ++ [x, y] ++ List.replicate c .vertical) p b 0 0 0 =
      some (a + 1, y, p - a - (if b then x.arity.2 else x.arity.1), a + x.arity.1,
        a + x.arity.2) := by
  rw [List.append_assoc, locate_replicate_append, if_neg (by omega)]
  simp only [List.cons_append, List.nil_append, locate, Nat.zero_add]
  rw [if_neg (by omega), if_pos (by omega)]

/-- In a row `a` lines, `x`, `y`, `c` lines: a position among the right lines. -/
theorem locate_whisker_right (a c : ℕ) (x y : FundamentalTangle) (p : ℕ) (b : Bool)
    (hp : a + (if b then x.arity.2 else x.arity.1) + (if b then y.arity.2 else y.arity.1) ≤ p)
    (hp' : p < a + (if b then x.arity.2 else x.arity.1) + (if b then y.arity.2 else y.arity.1) +
      c) :
    locate (List.replicate a .vertical ++ [x, y] ++ List.replicate c .vertical) p b 0 0 0 =
      some (a + 2 + (p - a - (if b then x.arity.2 else x.arity.1) -
          (if b then y.arity.2 else y.arity.1)), .vertical, 0,
        a + x.arity.1 + y.arity.1 + (p - a - (if b then x.arity.2 else x.arity.1) -
          (if b then y.arity.2 else y.arity.1)),
        a + x.arity.2 + y.arity.2 + (p - a - (if b then x.arity.2 else x.arity.1) -
          (if b then y.arity.2 else y.arity.1))) := by
  rw [List.append_assoc, locate_replicate_append, if_neg (by omega)]
  simp only [List.cons_append, List.nil_append, locate, Nat.zero_add]
  rw [if_neg (by omega), if_neg (by omega),
    DiagramPiece.locate_replicate_vertical _ _ _ _ _ _ (by omega)]

/-- Up through a vertical line. -/
theorem trace_up_vertical (ls : List (List FundamentalTangle)) {f ℓ ℓ' p j e o₁ o₂ : ℕ}
    (hℓ : ℓ' = ℓ + 1) (h : locate (ls.getD ℓ []) p true 0 0 0 = some (j, .vertical, e, o₁, o₂)) :
    traceString ls (f + 1) ℓ' p true = traceString ls f ℓ o₁ true := by
  subst hℓ
  simp only [traceString, h]

/-- Up into a maximum: one label, then down. -/
theorem trace_up_localMax (ls : List (List FundamentalTangle)) {f ℓ ℓ' p p' j e o₁ o₂ : ℕ}
    (hℓ : ℓ' = ℓ + 1) (hp : p' = o₂ + 1 - e)
    (h : locate (ls.getD ℓ []) p true 0 0 0 = some (j, .localMax, e, o₁, o₂)) :
    ∃ a, traceString ls (f + 1) ℓ' p true =
      Prod.map (a :: ·) id (traceString ls f ℓ' p' false) := by
  subst hℓ hp
  simp only [traceString, h]
  exact ⟨_, rfl⟩

/-- Down through a vertical line. -/
theorem trace_down_vertical (ls : List (List FundamentalTangle)) {f ℓ ℓ' p j e o₁ o₂ : ℕ}
    (hl : ℓ ≠ ls.length) (hℓ : ℓ' = ℓ + 1)
    (h : locate (ls.getD ℓ []) p false 0 0 0 = some (j, .vertical, e, o₁, o₂)) :
    traceString ls (f + 1) ℓ p false = traceString ls f ℓ' o₂ false := by
  subst hℓ
  simp only [traceString, hl, h, if_false]

/-- Down into a minimum: one label, then up. -/
theorem trace_down_localMin (ls : List (List FundamentalTangle)) {f ℓ p p' j e o₁ o₂ : ℕ}
    (hl : ℓ ≠ ls.length) (hp : p' = o₁ + 1 - e)
    (h : locate (ls.getD ℓ []) p false 0 0 0 = some (j, .localMin, e, o₁, o₂)) :
    ∃ a, traceString ls (f + 1) ℓ p false = Prod.map (a :: ·) id (traceString ls f ℓ p' true) := by
  subst hp
  simp only [traceString, hl, h, if_false]
  exact ⟨_, rfl⟩

/-- Down through a crossing: one label. -/
theorem trace_down_cross (ls : List (List FundamentalTangle)) {f ℓ ℓ' p p' j e o₁ o₂ : ℕ}
    (b : Bool) (hl : ℓ ≠ ls.length) (hℓ : ℓ' = ℓ + 1) (hp : p' = o₂ + 1 - e)
    (h : locate (ls.getD ℓ []) p false 0 0 0 = some (j, FundamentalTangle.cross b, e, o₁, o₂)) :
    ∃ a, traceString ls (f + 1) ℓ p false =
      Prod.map (a :: ·) id (traceString ls f ℓ' p' false) := by
  subst hℓ hp
  cases b <;> simp only [FundamentalTangle.cross, Bool.false_eq_true, ↓reduceIte] at h <;>
    simp only [traceString, hl, h, if_false] <;> exact ⟨_, rfl⟩

/-- A crossing has two endpoints on each side. -/
theorem arity_cross (b : Bool) : (FundamentalTangle.cross b).arity = (2, 2) := by
  cases b <;> rfl

/-- The first row of the curl on `2j`. -/
theorem curlRow_top (D : BottomTangleDiagram n) (ε : Fin n → ℤˣ) (j : Fin n) :
    (D.signedRows ε).getD (D.rows.length + 3 * (j : ℕ)) [] =
      List.replicate (2 * (j : ℕ)) .vertical ++ [.vertical, .localMax] ++
        List.replicate (2 * n - 2 * (j : ℕ) - 1) .vertical := by
  have h := signedRows_getD D ε j 0 (by norm_num)
  rw [Nat.add_zero] at h
  rw [h]
  rfl

/-- The second row of the curl on `2j`. -/
theorem curlRow_mid (D : BottomTangleDiagram n) (ε : Fin n → ℤˣ) (j : Fin n) :
    (D.signedRows ε).getD (D.rows.length + 3 * (j : ℕ) + 1) [] =
      List.replicate (2 * (j : ℕ)) .vertical ++ [FundamentalTangle.cross (decide (ε j = 1)),
        .vertical] ++ List.replicate (2 * n - 2 * (j : ℕ) - 1) .vertical := by
  rw [signedRows_getD D ε j 1 (by norm_num)]
  rfl

/-- The third row of the curl on `2j`. -/
theorem curlRow_bot (D : BottomTangleDiagram n) (ε : Fin n → ℤˣ) (j : Fin n) :
    (D.signedRows ε).getD (D.rows.length + 3 * (j : ℕ) + 2) [] =
      List.replicate (2 * (j : ℕ)) .vertical ++ [.vertical, .localMin] ++
        List.replicate (2 * n - 2 * (j : ℕ) - 1) .vertical := by
  rw [signedRows_getD D ε j 2 (by norm_num)]
  rfl

/-- The rows of the curls are not the last boundary. -/
theorem curlRow_ne_length (D : BottomTangleDiagram n) (ε : Fin n → ℤˣ) (j : Fin n) (r : ℕ)
    (hr : r < 3) :
    D.rows.length + 3 * (j : ℕ) + r ≠ (D.signedRows ε).length := by
  rw [signedRows_length]
  have := j.isLt
  omega

/-- Up through the curl on `2j` at a position `q ≠ 2j`: three vertical segments, no label. -/
theorem trace_up_curl (D : BottomTangleDiagram n) (ε : Fin n → ℤˣ) (j : Fin n) (q : ℕ)
    (hq : q < 2 * n) (hqj : q ≠ 2 * (j : ℕ)) (f : ℕ) :
    traceString (D.signedRows ε) (f + 3) (D.rows.length + 3 * (j : ℕ) + 3) q true =
      traceString (D.signedRows ε) f (D.rows.length + 3 * (j : ℕ)) q true := by
  have hj := j.isLt
  rcases lt_or_gt_of_ne hqj with hlt | hgt
  · have h2 : locate ((D.signedRows ε).getD (D.rows.length + 3 * (j : ℕ) + 2) []) q true 0 0 0 =
        some (q, .vertical, 0, q, q) := by
      rw [curlRow_bot]
      exact locate_whisker_left _ _ _ _ _ _ hlt
    have h1 : locate ((D.signedRows ε).getD (D.rows.length + 3 * (j : ℕ) + 1) []) q true 0 0 0 =
        some (q, .vertical, 0, q, q) := by
      rw [curlRow_mid]
      exact locate_whisker_left _ _ _ _ _ _ hlt
    have h0 : locate ((D.signedRows ε).getD (D.rows.length + 3 * (j : ℕ)) []) q true 0 0 0 =
        some (q, .vertical, 0, q, q) := by
      rw [curlRow_top]
      exact locate_whisker_left _ _ _ _ _ _ hlt
    rw [show f + 3 = f + 2 + 1 by omega, trace_up_vertical _ (by omega) h2,
      trace_up_vertical _ (by omega) h1, trace_up_vertical _ (by omega) h0]
  · have h2 : locate ((D.signedRows ε).getD (D.rows.length + 3 * (j : ℕ) + 2) []) q true 0 0 0 =
        some (q + 1, .vertical, 0, q + 2, q) := by
      rw [curlRow_bot, locate_whisker_right _ _ _ _ _ _ (by simp [FundamentalTangle.arity]; omega)
        (by simp [FundamentalTangle.arity]; omega)]
      simp [FundamentalTangle.arity]
      omega
    have h1 : locate ((D.signedRows ε).getD (D.rows.length + 3 * (j : ℕ) + 1) []) (q + 2) true
        0 0 0 = some (q + 1, .vertical, 0, q + 2, q + 2) := by
      rw [curlRow_mid, locate_whisker_right _ _ _ _ _ _
        (by simp only [arity_cross]; simp [FundamentalTangle.arity]; omega)
        (by simp only [arity_cross]; simp [FundamentalTangle.arity]; omega)]
      simp only [arity_cross]; simp [FundamentalTangle.arity]
      omega
    have h0 : locate ((D.signedRows ε).getD (D.rows.length + 3 * (j : ℕ)) []) (q + 2) true
        0 0 0 = some (q + 1, .vertical, 0, q, q + 2) := by
      rw [curlRow_top, locate_whisker_right _ _ _ _ _ _ (by simp [FundamentalTangle.arity]; omega)
        (by simp [FundamentalTangle.arity]; omega)]
      simp [FundamentalTangle.arity]
      omega
    rw [show f + 3 = f + 2 + 1 by omega, trace_up_vertical _ (by omega) h2,
      trace_up_vertical _ (by omega) h1, trace_up_vertical _ (by omega) h0]

/-- Down through the curl on `2j` at a position `q ≠ 2j`: three vertical segments, no label. -/
theorem trace_down_curl (D : BottomTangleDiagram n) (ε : Fin n → ℤˣ) (j : Fin n) (q : ℕ)
    (hq : q < 2 * n) (hqj : q ≠ 2 * (j : ℕ)) (f : ℕ) :
    traceString (D.signedRows ε) (f + 3) (D.rows.length + 3 * (j : ℕ)) q false =
      traceString (D.signedRows ε) f (D.rows.length + 3 * (j : ℕ) + 3) q false := by
  have hj := j.isLt
  rcases lt_or_gt_of_ne hqj with hlt | hgt
  · have h0 : locate ((D.signedRows ε).getD (D.rows.length + 3 * (j : ℕ)) []) q false 0 0 0 =
        some (q, .vertical, 0, q, q) := by
      rw [curlRow_top]
      exact locate_whisker_left _ _ _ _ _ _ hlt
    have h1 : locate ((D.signedRows ε).getD (D.rows.length + 3 * (j : ℕ) + 1) []) q false
        0 0 0 = some (q, .vertical, 0, q, q) := by
      rw [curlRow_mid]
      exact locate_whisker_left _ _ _ _ _ _ hlt
    have h2 : locate ((D.signedRows ε).getD (D.rows.length + 3 * (j : ℕ) + 2) []) q false
        0 0 0 = some (q, .vertical, 0, q, q) := by
      rw [curlRow_bot]
      exact locate_whisker_left _ _ _ _ _ _ hlt
    have hn0 : D.rows.length + 3 * (j : ℕ) ≠ (D.signedRows ε).length := by
      simpa using curlRow_ne_length D ε j 0 (by norm_num)
    rw [show f + 3 = f + 2 + 1 by omega, trace_down_vertical _ hn0 rfl h0,
      trace_down_vertical _ (curlRow_ne_length D ε j 1 (by norm_num)) rfl h1,
      trace_down_vertical (ℓ' := D.rows.length + 3 * (j : ℕ) + 3) _
        (curlRow_ne_length D ε j 2 (by norm_num)) (by omega) h2]
  · have h0 : locate ((D.signedRows ε).getD (D.rows.length + 3 * (j : ℕ)) []) q false 0 0 0 =
        some (q + 1, .vertical, 0, q, q + 2) := by
      rw [curlRow_top, locate_whisker_right _ _ _ _ _ _ (by simp [FundamentalTangle.arity]; omega)
        (by simp [FundamentalTangle.arity]; omega)]
      simp [FundamentalTangle.arity]
      omega
    have h1 : locate ((D.signedRows ε).getD (D.rows.length + 3 * (j : ℕ) + 1) []) (q + 2) false
        0 0 0 = some (q + 1, .vertical, 0, q + 2, q + 2) := by
      rw [curlRow_mid, locate_whisker_right _ _ _ _ _ _
        (by simp only [arity_cross]; simp [FundamentalTangle.arity]; omega)
        (by simp only [arity_cross]; simp [FundamentalTangle.arity]; omega)]
      simp only [arity_cross]; simp [FundamentalTangle.arity]
      omega
    have h2 : locate ((D.signedRows ε).getD (D.rows.length + 3 * (j : ℕ) + 2) []) (q + 2) false
        0 0 0 = some (q + 1, .vertical, 0, q + 2, q) := by
      rw [curlRow_bot, locate_whisker_right _ _ _ _ _ _ (by simp [FundamentalTangle.arity]; omega)
        (by simp [FundamentalTangle.arity]; omega)]
      simp [FundamentalTangle.arity]
      omega
    have hn0 : D.rows.length + 3 * (j : ℕ) ≠ (D.signedRows ε).length := by
      simpa using curlRow_ne_length D ε j 0 (by norm_num)
    rw [show f + 3 = f + 2 + 1 by omega, trace_down_vertical _ hn0 rfl h0,
      trace_down_vertical _ (curlRow_ne_length D ε j 1 (by norm_num)) rfl h1,
      trace_down_vertical (ℓ' := D.rows.length + 3 * (j : ℕ) + 3) _
        (curlRow_ne_length D ε j 2 (by norm_num)) (by omega) h2]

/-- Round the curl on `2i`, from above it at `2i` going down: seven segments, four labels. -/
theorem trace_round_curl (D : BottomTangleDiagram n) (ε : Fin n → ℤˣ) (i : Fin n) (f : ℕ) :
    ∃ L : List Label, L.length = 4 ∧
      traceString (D.signedRows ε) (f + 7) (D.rows.length + 3 * (i : ℕ)) (2 * (i : ℕ)) false =
        Prod.map (L ++ ·) id (traceString (D.signedRows ε) f
          (D.rows.length + 3 * (i : ℕ) + 3) (2 * (i : ℕ)) false) := by
  have hi := i.isLt
  have hn0 : D.rows.length + 3 * (i : ℕ) ≠ (D.signedRows ε).length := by
    simpa using curlRow_ne_length D ε i 0 (by norm_num)
  have hn1 := curlRow_ne_length D ε i 1 (by norm_num)
  have hn2 := curlRow_ne_length D ε i 2 (by norm_num)
  have h1 : locate ((D.signedRows ε).getD (D.rows.length + 3 * (i : ℕ)) []) (2 * (i : ℕ)) false
      0 0 0 = some (2 * (i : ℕ), .vertical, 0, 2 * (i : ℕ), 2 * (i : ℕ)) := by
    rw [curlRow_top, locate_whisker_fst _ _ _ _ _ _ le_rfl (by simp [FundamentalTangle.arity])]
    simp
  have h2 : locate ((D.signedRows ε).getD (D.rows.length + 3 * (i : ℕ) + 1) []) (2 * (i : ℕ))
      false 0 0 0 = some (2 * (i : ℕ), FundamentalTangle.cross (decide (ε i = 1)), 0,
        2 * (i : ℕ), 2 * (i : ℕ)) := by
    rw [curlRow_mid, locate_whisker_fst _ _ _ _ _ _ le_rfl (by simp only [arity_cross]; simp)]
    simp
  have h3 : locate ((D.signedRows ε).getD (D.rows.length + 3 * (i : ℕ) + 2) [])
      (2 * (i : ℕ) + 1) false 0 0 0 =
        some (2 * (i : ℕ) + 1, .localMin, 0, 2 * (i : ℕ) + 1, 2 * (i : ℕ) + 1) := by
    rw [curlRow_bot, locate_whisker_snd _ _ _ _ _ _ (by simp [FundamentalTangle.arity])
      (by simp [FundamentalTangle.arity])]
    simp [FundamentalTangle.arity]
  have h4 : locate ((D.signedRows ε).getD (D.rows.length + 3 * (i : ℕ) + 1) [])
      (2 * (i : ℕ) + 2) true 0 0 0 =
        some (2 * (i : ℕ) + 1, .vertical, 0, 2 * (i : ℕ) + 2, 2 * (i : ℕ) + 2) := by
    rw [curlRow_mid, locate_whisker_snd _ _ _ _ _ _ (by simp only [arity_cross]; simp)
      (by simp only [arity_cross]; simp [FundamentalTangle.arity])]
    simp only [arity_cross]
    simp
  have h5 : locate ((D.signedRows ε).getD (D.rows.length + 3 * (i : ℕ)) [])
      (2 * (i : ℕ) + 2) true 0 0 0 =
        some (2 * (i : ℕ) + 1, .localMax, 1, 2 * (i : ℕ) + 1, 2 * (i : ℕ) + 1) := by
    rw [curlRow_top, locate_whisker_snd _ _ _ _ _ _ (by simp [FundamentalTangle.arity])
      (by simp [FundamentalTangle.arity])]
    simp [FundamentalTangle.arity]
  have h6 : locate ((D.signedRows ε).getD (D.rows.length + 3 * (i : ℕ) + 1) [])
      (2 * (i : ℕ) + 1) false 0 0 0 = some (2 * (i : ℕ),
        FundamentalTangle.cross (decide (ε i = 1)), 1, 2 * (i : ℕ), 2 * (i : ℕ)) := by
    rw [curlRow_mid, locate_whisker_fst _ _ _ _ _ _ (by omega) (by simp only [arity_cross]; simp)]
    simp
  have h7 : locate ((D.signedRows ε).getD (D.rows.length + 3 * (i : ℕ) + 2) []) (2 * (i : ℕ))
      false 0 0 0 = some (2 * (i : ℕ), .vertical, 0, 2 * (i : ℕ), 2 * (i : ℕ)) := by
    rw [curlRow_bot, locate_whisker_fst _ _ _ _ _ _ le_rfl (by simp [FundamentalTangle.arity])]
    simp
  obtain ⟨a2, e2⟩ := trace_down_cross (f := f + 5) (ℓ' := D.rows.length + 3 * (i : ℕ) + 2)
    (p' := 2 * (i : ℕ) + 1) _ _ hn1 (by omega) (by omega) h2
  obtain ⟨a3, e3⟩ := trace_down_localMin (f := f + 4) (p' := 2 * (i : ℕ) + 2) _ hn2 (by omega) h3
  obtain ⟨a5, e5⟩ := trace_up_localMax (f := f + 2) (ℓ' := D.rows.length + 3 * (i : ℕ) + 1)
    (p' := 2 * (i : ℕ) + 1) _ (by omega) (by omega) h5
  obtain ⟨a6, e6⟩ := trace_down_cross (f := f + 1) (ℓ' := D.rows.length + 3 * (i : ℕ) + 2)
    (p' := 2 * (i : ℕ)) _ _ hn1 (by omega) (by omega) h6
  refine ⟨[a2, a3, a5, a6], rfl, ?_⟩
  rw [show f + 7 = f + 6 + 1 by omega, trace_down_vertical _ hn0 rfl h1,
    show f + 6 = f + 5 + 1 by omega, e2, show f + 5 = f + 4 + 1 by omega, e3,
    show f + 4 = f + 3 + 1 by omega,
    trace_up_vertical (ℓ' := D.rows.length + 3 * (i : ℕ) + 2) _ (by omega) h4,
    show f + 3 = f + 2 + 1 by omega, e5, e6,
    trace_down_vertical (ℓ' := D.rows.length + 3 * (i : ℕ) + 3) _ hn2 (by omega) h7]
  rcases traceString (D.signedRows ε) f (D.rows.length + 3 * (i : ℕ) + 3) (2 * (i : ℕ)) false
    with ⟨_, _⟩
  rfl

/-- Up through the curls `k - 1, …, 0` at an odd position: `3k` vertical segments. -/
theorem trace_up_curls (D : BottomTangleDiagram n) (ε : Fin n → ℤˣ) (q : ℕ) (hq : q < 2 * n)
    (hodd : q % 2 = 1) (f : ℕ) : ∀ k, k ≤ n →
      traceString (D.signedRows ε) (f + 3 * k) (D.rows.length + 3 * k) q true =
        traceString (D.signedRows ε) f D.rows.length q true
  | 0, _ => by simp
  | k + 1, hk => by
    have h := trace_up_curl D ε ⟨k, by omega⟩ q hq (by simp; omega) (f + 3 * k)
    simp only at h
    rw [show f + 3 * (k + 1) = f + 3 * k + 3 by ring,
      show D.rows.length + 3 * (k + 1) = D.rows.length + 3 * k + 3 by ring, h,
      trace_up_curls D ε q hq hodd f k (by omega)]

/-- Down through the curls `a, …, a + k - 1` at a position that carries none of them. -/
theorem trace_down_curls (D : BottomTangleDiagram n) (ε : Fin n → ℤˣ) (q : ℕ) (hq : q < 2 * n)
    (f : ℕ) : ∀ k a, a + k ≤ n → (∀ j, a ≤ j → j < a + k → q ≠ 2 * j) →
      traceString (D.signedRows ε) (f + 3 * k) (D.rows.length + 3 * a) q false =
        traceString (D.signedRows ε) f (D.rows.length + 3 * (a + k)) q false
  | 0, a, _, _ => by simp
  | k + 1, a, hk, hj => by
    have h := trace_down_curl D ε ⟨a, by omega⟩ q hq (by simp; exact hj a le_rfl (by omega))
      (f + 3 * k)
    simp only at h
    rw [show f + 3 * (k + 1) = f + 3 * k + 3 by ring, h,
      show D.rows.length + 3 * a + 3 = D.rows.length + 3 * (a + 1) by ring,
      trace_down_curls D ε q hq f k (a + 1) (by omega) (fun j h1 h2 => hj j (by omega) (by omega))]
    congr 2
    ring

/-- Down from the bottom of `D` at `2i`: round the curl on `2i`, out at the bottom at `2i`, with
four labels. -/
theorem trace_down_from_bottom (D : BottomTangleDiagram n) (ε : Fin n → ℤˣ) (i : Fin n) :
    ∃ L : List Label, L.length = 4 ∧
      traceString (D.signedRows ε) (3 * (n - i - 1) + 1 + 7 + 3 * i) D.rows.length (2 * (i : ℕ))
        false = (L, some (2 * (i : ℕ))) := by
  have hi := i.isLt
  have h1 : traceString (D.signedRows ε) (3 * (n - i - 1) + 1 + 7 + 3 * i) D.rows.length
      (2 * (i : ℕ)) false = traceString (D.signedRows ε) (3 * (n - i - 1) + 1 + 7)
        (D.rows.length + 3 * (i : ℕ)) (2 * (i : ℕ)) false := by
    have := trace_down_curls D ε (2 * i) (by omega) (3 * (n - i - 1) + 1 + 7) i 0 (by omega)
      (fun j _ h2 => by omega)
    rwa [Nat.mul_zero, Nat.add_zero, Nat.zero_add] at this
  obtain ⟨L, hL, h2⟩ := trace_round_curl D ε i (3 * (n - i - 1) + 1)
  have h3 := trace_down_curls D ε (2 * i) (by omega) 1 (n - i - 1) (i + 1) (by omega)
    (fun j h1 _ => by omega)
  rw [Nat.add_comm 1 (3 * (n - i - 1))] at h3
  refine ⟨L, hL, ?_⟩
  rw [h1, h2, show D.rows.length + 3 * (i : ℕ) + 3 = D.rows.length + 3 * ((i : ℕ) + 1) by ring, h3,
    show D.rows.length + 3 * ((i : ℕ) + 1 + (n - i - 1)) = (D.signedRows ε).length by
      rw [signedRows_length]; omega]
  simp [traceString]

/-- The curls have `3n(2n + 1)` pieces. -/
theorem curlsTangles_flatten_length (ε : Fin n → ℤˣ) :
    (curlsTangles n ε).flatten.length = n * (3 * (2 * n + 1)) := by
  have key : ∀ L : List (Fin n),
      ((L.map fun i : Fin n => curlTangles (2 * n) (2 * (i : ℕ)) (ε i)).flatten).flatten.length =
        L.length * (3 * (2 * n + 1)) := by
    intro L
    induction L with
    | nil => simp
    | cons i L ih =>
      have hi := i.isLt
      have hg : (curlTangles (2 * n) (2 * (i : ℕ)) (ε i)).flatten.length = 3 * (2 * n + 1) := by
        simp [curlTangles]
        omega
      rw [List.map_cons, List.flatten_cons, List.flatten_append, List.length_append, hg, ih,
        List.length_cons]
      ring
  rw [curlsTangles, key, List.length_finRange]

/-- The string of component `i` of `D` with the curls: that of `D`, then round the curl. -/
theorem traceComponent_signedRows (D : BottomTangleDiagram n) (ε : Fin n → ℤˣ) (i : Fin n) :
    ∃ L : List Label, L.length = 4 ∧ traceComponent (D.signedRows ε) i =
      ((traceComponent D.rows i).1 ++ L, some (2 * (i : ℕ))) := by
  have hi := i.isLt
  obtain ⟨L, hL, hdown⟩ := trace_down_from_bottom D ε i
  refine ⟨L, hL, ?_⟩
  have hD := D.ends i
  unfold traceComponent at hD ⊢
  have happ := traceString_append D.rows (curlsTangles n ε) _ _ _ _ le_rfl _ hD _
    (by rw [← signedRows, hdown]; rfl)
  rw [← signedRows, hdown] at happ
  have hup := trace_up_curls D ε (2 * i + 1) (by omega) (by omega)
    (D.rows.flatten.length + D.rows.flatten.length.succ + (3 * (n - i - 1) + 1 + 7 + 3 * i)) n le_rfl
  rw [happ] at hup
  have hlen := signedRows_length D ε
  have hflat : (D.signedRows ε).flatten.length =
      D.rows.flatten.length + n * (3 * (2 * n + 1)) := by
    rw [signedRows, List.flatten_append, List.length_append, curlsTangles_flatten_length]
  rw [hlen, traceString_mono _ _ _ _ _ _ ?_ (by rw [hup]; rfl), hup]
  · rfl
  · rw [hflat]
    have h1 : 3 * (n - i - 1) + 3 * i ≤ 3 * n := by omega
    have h2 : 1 ≤ n := by omega
    nlinarith

/-- The strings of `D` followed by the curls end where they began. -/
theorem signedEnds (D : BottomTangleDiagram n) (ε : Fin n → ℤˣ) : D.SignedEnds ε := by
  intro i
  obtain ⟨L, -, h⟩ := traceComponent_signedRows D ε i
  rw [h]

/-- Each curl has four labels: its maximum, its crossing, its minimum. -/
theorem curlTangles_labels (a c : ℕ) (b : Bool) :
    ([List.replicate a .vertical ++ [.vertical, .localMax] ++ List.replicate c .vertical,
      List.replicate a .vertical ++ [FundamentalTangle.cross b, .vertical] ++
        List.replicate c .vertical,
      List.replicate a .vertical ++ [.vertical, .localMin] ++
        List.replicate c .vertical].flatten.map
      fun t => if t = .vertical then 0 else (t.arity.1 + t.arity.2) / 2).sum = 4 := by
  cases b <;> simp [FundamentalTangle.cross, FundamentalTangle.arity, List.sum_replicate]

/-- The curls have `4n` labels. -/
theorem curlsTangles_labels (ε : Fin n → ℤˣ) :
    ((curlsTangles n ε).flatten.map
      fun t => if t = .vertical then 0 else (t.arity.1 + t.arity.2) / 2).sum = 4 * n := by
  have key : ∀ L : List (Fin n),
      (((L.map fun i : Fin n => curlTangles (2 * n) (2 * (i : ℕ)) (ε i)).flatten).flatten.map
        fun t => if t = .vertical then 0 else (t.arity.1 + t.arity.2) / 2).sum = 4 * L.length := by
    intro L
    induction L with
    | nil => simp
    | cons i L ih =>
      rw [List.map_cons, List.flatten_cons, List.flatten_append, List.map_append, List.sum_append,
        ih, curlTangles, curlTangles_labels, List.length_cons]
      ring
  rw [curlsTangles, key, List.length_finRange]

/-- The strings of `D` followed by the curls meet every label once. -/
theorem signedCovers (D : BottomTangleDiagram n) (ε : Fin n → ℤˣ) : D.SignedCovers ε := by
  choose L hL h using traceComponent_signedRows D ε
  unfold SignedCovers
  simp only [h, List.length_append, hL, List.sum_ofFn]
  rw [signedRows, List.flatten_append, List.map_append, List.sum_append, curlsTangles_labels,
    ← D.covers, List.sum_ofFn, Finset.sum_add_distrib]
  simp
  ring

end BottomTangleDiagram
