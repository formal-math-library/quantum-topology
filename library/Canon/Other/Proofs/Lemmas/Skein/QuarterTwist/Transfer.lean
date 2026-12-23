import Canon.Other.Proofs.Lemmas.Skein.QuarterTwist.Offset
import Mathlib.Algebra.Algebra.Basic
import Mathlib.LinearAlgebra.Span.Basic

/-!
# From the parameter `A` to `i A`

Let two valuations of chord diagrams obey the skein relation with parameters `A` and `i A`, where
`i² = -1`, and let a linear map send the value of every crossingless diagram on given ports to `i`
to its corrected degree times the other value. Then it does so for every diagram on these ports.
-/

namespace Canon.ChordCalculus

variable {β R K K' : Type*} [CommRing R] [AddCommGroup K] [Module R K] [AddCommGroup K']
  [Module R K'] {pos disc : β × Bool → ℕ}

/-- The value of diagrams obeys the Kauffman relation with parameter `A`, and does not change when
a chord is turned round or neighbouring chords that do not cross are exchanged. -/
structure IsKauffmanValue (pos disc : β × Bool → ℕ) (A : Rˣ)
    (v : List (Port β × Port β) → K) : Prop where
  flip : ∀ pre a b post, IsState disc (pre ++ (a, b) :: post) →
    v (pre ++ (b, a) :: post) = v (pre ++ (a, b) :: post)
  swap : ∀ pre x y post, IsState disc (pre ++ x :: y :: post) → ¬Cross pos x y →
    v (pre ++ y :: x :: post) = v (pre ++ x :: y :: post)
  upper_first : ∀ pre a b c d post, IsState disc (pre ++ (a, c) :: (b, d) :: post) →
    key pos a < key pos b → key pos b < key pos c → key pos c < key pos d →
    v (pre ++ (a, c) :: (b, d) :: post) = (A : R) • v (pre ++ (a, b) :: (c, d) :: post) +
      (↑A⁻¹ : R) • v (pre ++ (a, d) :: (b, c) :: post)
  lower_first : ∀ pre a b c d post, IsState disc (pre ++ (b, d) :: (a, c) :: post) →
    key pos a < key pos b → key pos b < key pos c → key pos c < key pos d →
    v (pre ++ (b, d) :: (a, c) :: post) = (↑A⁻¹ : R) • v (pre ++ (a, b) :: (c, d) :: post) +
      (A : R) • v (pre ++ (a, d) :: (b, c) :: post)

/-- Exchanging the order of the chords keeps the correction, so the corrected degree changes as
the degree does. -/
lemma offsetDegree_congr {c : ℕ → ZMod 2} {l l' : List (Port β × Port β)} {k : ZMod 4}
    (hl : IsState disc l) (hl' : IsState disc l') (h : (ends l).Perm (ends l'))
    (hd : twistDegree (l'.map (Prod.map (key pos) (key pos))) =
      twistDegree (l.map (Prod.map (key pos) (key pos))) + k) :
    offsetDegree pos disc c l' = offsetDegree pos disc c l + k := by
  rw [offsetDegree, offsetDegree, offsetShift_congr hl hl' h, hd]
  ring

lemma pow_val_add {i : R} (hi : i ^ 4 = 1) (x y : ZMod 4) :
    i ^ (x + y).val = i ^ x.val * i ^ y.val := by
  rw [← pow_add, ZMod.val_add, ← pow_eq_pow_mod _ hi]

/-- A chord turned round still lies in one disc. -/
lemma disc_eq_turn {pre post : List (Port β × Port β)} {a b : Port β}
    (hs : IsState disc (pre ++ (a, b) :: post)) :
    ∀ c ∈ pre ++ (b, a) :: post, disc (side c.1) = disc (side c.2) := by
  intro c hc
  simp only [List.mem_append, List.mem_cons] at hc
  rcases hc with h | rfl | h
  · exact hs.disc_eq c (by simp [h])
  · exact (hs.disc_eq (a, b) (by simp)).symm
  · exact hs.disc_eq c (by simp [h])

/-- Turning a chord round keeps the number of crossings. -/
lemma crossCount_turn {α : Type*} [LinearOrder α] (pre : List (α × α)) (a b : α)
    (post : List (α × α)) :
    crossCount (pre ++ (b, a) :: post) = crossCount (pre ++ (a, b) :: post) := by
  have h₁ : ∀ z, crossNum (b, a) z = crossNum (a, b) z := fun z => by
    simp only [crossNum]; congr 1; exact propext (crosses_swap_left (a, b) z)
  have h₂ : ∀ z, crossNum z (b, a) = crossNum z (a, b) := fun z => by
    simp only [crossNum]; congr 1; exact propext (crosses_swap_right z (a, b))
  simp only [crossCount, List.map_append, List.map_cons, List.sum_append, List.sum_cons, h₂,
    funext h₁]

variable {A B : Rˣ} {i : R} {v : List (Port β × Port β) → K}
  {v' : List (Port β × Port β) → K'} {Θ : K →ₗ[R] K'}

/-- The map on all diagrams with given ports from the map on the crossingless ones. -/
theorem map_val_eq (hpos : Function.Injective pos)
    (hmono : ∀ s t, pos s ≤ pos t → disc s ≤ disc t) (hi : i * i = -1) (hB : (B : R) = i * A)
    (hv : IsKauffmanValue pos disc A v) (hv' : IsKauffmanValue pos disc B v')
    {χ : ℕ → ZMod 2} {S : List (Port β)}
    (h0 : ∀ m, IsState disc m → (ends m).Perm S → IsCrossingless pos m →
      Θ (v m) = i ^ (offsetDegree pos disc χ m).val • v' m)
    {l : List (Port β × Port β)} (hl : IsState disc l) (el : (ends l).Perm S) :
    Θ (v l) = i ^ (offsetDegree pos disc χ l).val • v' l := by
  classical
  have hi4 : i ^ 4 = 1 := by linear_combination (i * i - 1) * hi
  have hBinv : (↑B⁻¹ : R) = -i * (↑A⁻¹ : R) :=
    Units.inv_eq_of_mul_eq_one_right (by
      rw [hB]; linear_combination (-(A : R) * ↑A⁻¹) * hi + A.mul_inv)
  set kk := Prod.map (key pos) (key pos) with hkk
  have hflip : ∀ pre a b post, IsState disc (pre ++ (a, b) :: post) →
      Θ (v (pre ++ (a, b) :: post)) =
          i ^ (offsetDegree pos disc χ (pre ++ (a, b) :: post)).val • v' (pre ++ (a, b) :: post) →
        Θ (v (pre ++ (b, a) :: post)) =
          i ^ (offsetDegree pos disc χ (pre ++ (b, a) :: post)).val • v' (pre ++ (b, a) :: post) :=
              by
    intro pre a b post hs h
    rw [hv.flip pre a b post hs, hv'.flip pre a b post hs, h]
    congr 3
    refine ((offsetDegree_congr hs (hs.of_ends_perm ?_ (disc_eq_turn hs)) ?_ (k := 0) ?_).trans
      (add_zero _)).symm
    · simpa using List.Perm.append_left (ends pre) (List.Perm.swap b a (ends post))
    · simpa using List.Perm.append_left (ends pre) (List.Perm.swap b a (ends post))
    · simp [twistDegree_flip]
  induction hN : crossCount (l.map kk) using Nat.strong_induction_on generalizing l with
  | _ N ih =>
  have hinj := key_injective hpos
  let P : List (Port β × Port β) → Prop := fun m =>
    Θ (v m) = i ^ (offsetDegree pos disc χ m).val • v' m
  -- resolving two chords that cross
  have step : ∀ pre a b c d post, IsState disc (pre ++ (a, c) :: (b, d) :: post) →
      (ends (pre ++ (a, c) :: (b, d) :: post)).Perm S →
      crossCount ((pre ++ (a, c) :: (b, d) :: post).map kk) = N →
      key pos a < key pos b → key pos b < key pos c → key pos c < key pos d →
      P (pre ++ (a, c) :: (b, d) :: post) ∧ P (pre ++ (b, d) :: (a, c) :: post) := by
    intro pre a b c d post hs he₀ hN' hab hbc hcd
    have hs' := hs.perm ((List.Perm.swap _ _ post).append_left pre)
    have hx : Cross pos (a, c) (b, d) := by
      simp only [Cross, Crosses, Between, Prod.map_apply]
      grind
    have h1 := hs.disc_eq (a, c) (by simp)
    have h2 := hs.disc_eq (b, d) (by simp)
    have h3 := disc_eq_of_cross hmono h1 h2 hx
    set r := pre ++ post
    have hp' : (pre ++ (a, c) :: (b, d) :: post).Perm ((a, c) :: (b, d) :: r) :=
      List.perm_middle.trans (List.perm_middle.cons _)
    have hmk : ∀ x y : Port β × Port β,
        (ends (pre ++ (a, c) :: (b, d) :: post)).Perm (ends (pre ++ x :: y :: post)) →
        disc (side x.1) = disc (side x.2) → disc (side y.1) = disc (side y.2) →
        crossCount ((x :: y :: r).map kk) < crossCount (((a, c) :: (b, d) :: r).map kk) →
        P (pre ++ x :: y :: post) := by
      intro x y he hdx hdy hlt
      refine ih _ ?_ (hs.of_ends_perm he fun e he' => ?_)
        (he.symm.trans he₀) rfl
      · rw [crossCount_perm ((List.perm_middle.trans (List.perm_middle.cons x)).map kk), ← hN',
          crossCount_perm (hp'.map kk)]
        exact hlt
      · simp only [List.mem_append, List.mem_cons] at he'
        rcases he' with h | rfl | rfl | h
        · exact hs.disc_eq e (by simp [h])
        · exact hdx
        · exact hdy
        · exact hs.disc_eq e (by simp [h])
    have hnd := (hs.perm hp').nodup.map hinj
    have hnd' : (ends (((a, c) :: (b, d) :: r).map kk)).Nodup := by
      simpa [ends, hkk, List.map_flatMap, List.flatMap_map] using hnd
    have hA : P (pre ++ (a, b) :: (c, d) :: post) := by
      refine hmk _ _ (ends_smoothA pre post a b c d) h3 (h1.symm.trans (h3.trans h2)) ?_
      simp only [List.map_cons, hkk, Prod.map_apply] at hnd' ⊢
      exact crossCount_smooth_lt hx hnd'
    have hPB : P (pre ++ (a, d) :: (b, c) :: post) := by
      have hsB : IsState disc (pre ++ (a, d) :: (c, b) :: post) := by
        refine hs.of_ends_perm (ends_smoothB pre post a b c d) fun e he' => ?_
        simp only [List.mem_append, List.mem_cons] at he'
        rcases he' with h | rfl | rfl | h
        · exact hs.disc_eq e (by simp [h])
        · exact h3.trans h2
        · exact h1.symm.trans h3
        · exact hs.disc_eq e (by simp [h])
      have := hmk _ _ (ends_smoothB pre post a b c d) (h3.trans h2) (h1.symm.trans h3) (by
        simp only [List.map_cons, hkk, Prod.map_apply] at hnd' ⊢
        exact crossCount_smooth_lt' hx hnd')
      simpa [P] using hflip (pre ++ [(a, d)]) c b post (by simpa using hsB) (by simpa using this)
    have hmap : ∀ x y : Port β × Port β, (pre ++ x :: y :: post).map kk =
        pre.map kk ++ kk x :: kk y :: post.map kk := fun x y => by simp
    have hd := twistDegree_smooth (pre := pre.map kk) (post := post.map kk) hab hbc hcd (by
      simpa [ends, hkk, List.map_flatMap, List.flatMap_map] using hs.nodup.map hinj)
    have pA := ends_smoothA pre post a b c d
    have pB : (ends (pre ++ (a, c) :: (b, d) :: post)).Perm
        (ends (pre ++ (a, d) :: (b, c) :: post)) :=
      (ends_smoothB pre post a b c d).trans
          (ends_middle_perm (((List.Perm.swap b c []).cons d).cons a))
    have pS : (ends (pre ++ (b, d) :: (a, c) :: post)).Perm
        (ends (pre ++ (a, c) :: (b, d) :: post)) := ends_perm
            ((List.Perm.swap _ _ post).append_left pre)
    have sA : IsState disc (pre ++ (a, b) :: (c, d) :: post) := by
      refine hs.of_ends_perm pA fun e he' => ?_
      simp only [List.mem_append, List.mem_cons] at he'
      rcases he' with h | rfl | rfl | h
      · exact hs.disc_eq e (by simp [h])
      · exact h3
      · exact h1.symm.trans (h3.trans h2)
      · exact hs.disc_eq e (by simp [h])
    have sB : IsState disc (pre ++ (a, d) :: (b, c) :: post) := by
      refine hs.of_ends_perm pB fun e he' => ?_
      simp only [List.mem_append, List.mem_cons] at he'
      rcases he' with h | rfl | rfl | h
      · exact hs.disc_eq e (by simp [h])
      · exact h3.trans h2
      · exact (h1.symm.trans h3).symm
      · exact hs.disc_eq e (by simp [h])
    rw [show pre.map kk ++ (key pos a, key pos b) :: (key pos c, key pos d) :: post.map kk =
        (pre ++ (a, b) :: (c, d) :: post).map kk from (hmap (a, b) (c, d)).symm,
      show pre.map kk ++ (key pos a, key pos d) :: (key pos b, key pos c) :: post.map kk =
        (pre ++ (a, d) :: (b, c) :: post).map kk from (hmap (a, d) (b, c)).symm,
      show pre.map kk ++ (key pos a, key pos c) :: (key pos b, key pos d) :: post.map kk =
        (pre ++ (a, c) :: (b, d) :: post).map kk from (hmap (a, c) (b, d)).symm,
      show pre.map kk ++ (key pos b, key pos d) :: (key pos a, key pos c) :: post.map kk =
        (pre ++ (b, d) :: (a, c) :: post).map kk from (hmap (b, d) (a, c)).symm] at hd
    have hd₁ := And.intro
      (offsetDegree_congr (c := χ) hs sA pA hd.1)
      (And.intro
        (offsetDegree_congr (c := χ) (k := 3) hs sB pB
          (by rw [hd.2.1, show (3 : ZMod 4) = -1 from rfl, sub_eq_add_neg]))
        (And.intro
          (offsetDegree_congr (c := χ) (k := 3) hs' sA (pS.trans pA)
            (by rw [hd.2.2.1, show (3 : ZMod 4) = -1 from rfl, sub_eq_add_neg]))
          (offsetDegree_congr (c := χ) hs' sB (pS.trans pB) hd.2.2.2)))
    have p1 : ∀ x : ZMod 4, i ^ (x + 1).val = i ^ x.val * i := fun x => by
      rw [pow_val_add hi4, show (1 : ZMod 4).val = 1 from rfl, pow_one]
    have p3 : ∀ x : ZMod 4, i ^ (x + 3).val = i ^ x.val * -i := fun x => by
      rw [pow_val_add hi4, show (3 : ZMod 4).val = 3 from rfl]
      linear_combination (i ^ x.val * i) * hi
    constructor
    · show Θ (v (pre ++ (a, c) :: (b, d) :: post)) = _ • v' (pre ++ (a, c) :: (b, d) :: post)
      rw [hv.upper_first pre a b c d post hs hab hbc hcd,
        hv'.upper_first pre a b c d post hs hab hbc hcd, map_add, map_smul, map_smul, hA, hPB,
        hd₁.1, hd₁.2.1, p1, p3, hB, hBinv]
      module
    · show Θ (v (pre ++ (b, d) :: (a, c) :: post)) = _ • v' (pre ++ (b, d) :: (a, c) :: post)
      rw [hv.lower_first pre a b c d post hs' hab hbc hcd,
        hv'.lower_first pre a b c d post hs' hab hbc hcd, map_add, map_smul, map_smul, hA, hPB,
        hd₁.2.2.1, hd₁.2.2.2, p1, p3, hB, hBinv]
      module
  -- any two neighbouring chords that cross
  have key2 : ∀ pre x y post, IsState disc (pre ++ x :: y :: post) →
      (ends (pre ++ x :: y :: post)).Perm S → crossCount ((pre ++ x :: y :: post).map kk) = N →
      Cross pos x y → P (pre ++ x :: y :: post) := by
    -- turn both chords so that they start at their smaller ends
    suffices main : ∀ pre a c b d post, IsState disc (pre ++ (a, c) :: (b, d) :: post) →
        (ends (pre ++ (a, c) :: (b, d) :: post)).Perm S →
        crossCount ((pre ++ (a, c) :: (b, d) :: post).map kk) = N →
        key pos a < key pos c → key pos b < key pos d → Cross pos (a, c) (b, d) →
        P (pre ++ (a, c) :: (b, d) :: post) by
      have turnY : ∀ pre a c b d post, IsState disc (pre ++ (a, c) :: (b, d) :: post) →
          (ends (pre ++ (a, c) :: (b, d) :: post)).Perm S →
          crossCount ((pre ++ (a, c) :: (b, d) :: post).map kk) = N →
          key pos a < key pos c → key pos b ≠ key pos d → Cross pos (a, c) (b, d) →
          P (pre ++ (a, c) :: (b, d) :: post) := by
        intro pre a c b d post hs he hc hac hbd hx
        rcases lt_or_gt_of_ne hbd with h | h
        · exact main pre a c b d post hs he hc hac h hx
        · have hp : (ends (pre ++ (a, c) :: (b, d) :: post)).Perm
              (ends (pre ++ (a, c) :: (d, b) :: post)) :=
            ends_middle_perm (((List.Perm.swap d b []).cons c).cons a)
          have hs' : IsState disc (pre ++ (a, c) :: (d, b) :: post) :=
            hs.of_ends_perm hp fun e he' => disc_eq_turn (pre := pre ++ [(a, c)]) (a := b) (b := d)
              (post := post) (by simpa using hs) e (by simpa using he')
          have := main pre a c d b post hs' (hp.symm.trans he)
            (by
              rw [← hc]
              have e := crossCount_turn (pre.map kk ++ [kk (a, c)]) (key pos b) (key pos d)
                (post.map kk)
              simp only [List.append_assoc, List.cons_append, List.nil_append] at e
              simp only [hkk, List.map_append, List.map_cons, Prod.map_apply] at e ⊢
              exact e) hac h ((cross_flip_right pos b d _).2 hx)
          simpa [P] using hflip (pre ++ [(a, c)]) d b post
              (by simpa using hs') (by simpa using this)
      rintro pre ⟨a, c⟩ ⟨b, d⟩ post hs he hc hx
      have hnd : [key pos a, key pos c, key pos b, key pos d].Nodup := by
        refine (hs.nodup.map hinj).sublist ?_
        simp [List.map_append]
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true] at hnd
      rcases lt_or_gt_of_ne hnd.1.1 with h | h
      · exact turnY pre a c b d post hs he hc h hnd.2.2 hx
      · have hp : (ends (pre ++ (a, c) :: (b, d) :: post)).Perm
            (ends (pre ++ (c, a) :: (b, d) :: post)) :=
          ends_middle_perm (List.Perm.swap c a [b, d])
        have hs' : IsState disc (pre ++ (c, a) :: (b, d) :: post) :=
          hs.of_ends_perm hp (disc_eq_turn hs)
        exact hflip pre c a ((b, d) :: post) hs' (turnY pre c a b d post hs' (hp.symm.trans he)
          (by
            rw [← hc]
            have e := crossCount_turn (pre.map kk) (key pos a) (key pos c)
              (kk (b, d) :: post.map kk)
            simp only [hkk, List.map_append, List.map_cons, Prod.map_apply] at e ⊢
            exact e) h hnd.2.2 ((cross_flip_left pos a c _).2 hx))
    intro pre a c b d post hs he hc hac hbd hx
    simp only [Cross, Crosses, Between, Prod.map_apply] at hx
    have hnd : [key pos a, key pos c, key pos b, key pos d].Nodup := by
      refine (hs.nodup.map hinj).sublist ?_
      simp [List.map_append]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hnd
    have hne : key pos a ≠ key pos b := hnd.1.2.1
    rcases lt_or_gt_of_ne hne with h | h
    · exact (step pre a b c d post hs he hc h (by grind) (by grind)).1
    · have hp := (List.Perm.swap (b, d) (a, c) post).append_left pre
      exact (step pre b a d c post (hs.perm hp) ((ends_perm hp).symm.trans he)
        (by rw [← hc]; exact crossCount_perm (hp.symm.map kk)) h (by grind) (by grind)).2
  by_cases hc : IsCrossingless pos l
  · exact h0 l hl el hc
  simp only [IsCrossingless, not_forall, not_not] at hc
  obtain ⟨x, hx, y, hy, hxy⟩ := hc
  have hne : x ≠ y := fun h => not_crosses_self _ (h ▸ hxy : Cross pos x x)
  obtain ⟨r, hr⟩ : ∃ r, l.Perm (x :: y :: r) :=
    ⟨(l.erase x).erase y, (List.perm_cons_erase hx).trans
      ((List.perm_cons_erase ((List.mem_erase_of_ne hne.symm).2 hy)).cons x)⟩
  refine perm_invariant (Q := fun m => l.Perm m) (P := P) (fun _ _ h h' => h'.trans h) ?_ hr.symm []
    (by simpa using hr) ?_
  · intro pre x y post hp hm
    have hp₂ := hp.trans ((List.Perm.swap y x post).append_left pre)
    by_cases hxy : Cross pos x y
    · exact key2 pre y x post (hl.perm hp₂) ((ends_perm hp₂).symm.trans el)
        (by rw [← hN]; exact crossCount_perm (hp₂.symm.map kk))
        ((crosses_comm ((((hl.perm hp).nodup.map hinj).sublist (by simp [List.map_append])))).1 hxy)
    · have hn : [key pos x.1, key pos x.2, key pos y.1, key pos y.2].Nodup :=
        ((hl.perm hp).nodup.map hinj).sublist (by simp [List.map_append])
      show Θ (v (pre ++ y :: x :: post)) = _
      rw [hv.swap pre x y post (hl.perm hp) hxy, hv'.swap pre x y post (hl.perm hp) hxy, hm]
      congr 3
      refine ((offsetDegree_congr (k := 0) (hl.perm hp) (hl.perm hp₂)
        (ends_perm ((List.Perm.swap y x post).append_left pre)) ?_).trans (add_zero _)).symm
      simp only [List.map_append, List.map_cons, add_zero]
      exact twistDegree_swap _ _ hxy hn
  · exact key2 [] x y r (hl.perm hr) ((ends_perm hr).symm.trans el)
      (by rw [← hN]; exact crossCount_perm (hr.symm.map kk)) hxy

end Canon.ChordCalculus
