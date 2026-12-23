import Canon.Other.Proofs.Lemmas.Skein.NormalColouring.BoundaryHug
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin

/-!
# Colourings without strands parallel to the boundary

A chain of a colouring starts with a segment at a first corner, goes on along the boundary through
segments at all the corners it passes, and ends with a segment at a last corner: the strand of
these segments is parallel to the boundary. Without a chain the strands turning along the boundary
have a hug, and the exponent of their signed state is a balanced vector.

## Main definitions

* `Canon.TriangleGluing.HasBoundaryChain`: a strand parallel to the boundary.
* `Canon.TriangleGluing.signedExponent`: the exponent of the signed state.

## Main results

* `Canon.TriangleGluing.exists_isHug`: without a chain there is a hug.
* `Canon.TriangleGluing.IsHug.unique`: a colouring has one hug.
* `Canon.TriangleGluing.IsHug.eq_of_signedExponent_eq`: the exponent determines the colouring.
-/

noncomputable section

namespace Canon.TriangleGluing

variable {E F : Type*} (G : TriangleGluing E F)

/-- A step along the boundary over which segments of the colouring carry a strand. -/
def CarryStep (c : F × Fin 3 → ℕ) (a b : F × Fin 3) : Prop :=
  G.BoundaryStep a b ∧ (G.IsBoundarySide a → c a = 0 ∧ 0 < c (nextSide a)) ∧
    (¬G.IsBoundarySide a → 0 < c a)

/-- A strand coming from a boundary edge reaches the corner `k` turning along the boundary. -/
def IsCarried (c : F × Fin 3 → ℕ) (k : F × Fin 3) : Prop :=
  ∃ r d, G.IsBoundarySide (nextSide r) ∧ 0 < c r ∧ G.NextCorner r d ∧
    Relation.ReflTransGen (G.CarryStep c) d k

/-- Some strand turns along the boundary from one of its ends to the other. -/
def HasBoundaryChain (c : F × Fin 3 → ℕ) : Prop :=
  ∃ l, G.IsBoundarySide l ∧ 0 < c l ∧ G.IsCarried c l

/-- The exponent of the signed state: on each edge its value on either side. -/
def signedExponent (c H : F × Fin 3 → ℕ) (e : E) : ℤ :=
  G.signedSide c H (G.exists_side_eq e).choose

variable {G} [Finite F]

/-- Steps along the boundary into one corner come from one corner. -/
theorem boundaryStep_leftUnique {a a' b : F × Fin 3} (h : G.BoundaryStep a b)
    (h' : G.BoundaryStep a' b) : a = a' := by
  rcases h.2 with ⟨hl, hb⟩ | hb <;> rcases h'.2 with ⟨hl', hb'⟩ | hb'
  · simpa using congrArg nextSide (G.nextCorner_leftUnique hb hb')
  · exact absurd (by rwa [← G.nextCorner_leftUnique hb hb', nextSide_prevSide]) h'.1
  · exact absurd (by rwa [← G.nextCorner_leftUnique hb' hb, nextSide_prevSide]) h.1
  · exact G.nextCorner_leftUnique hb hb'

/-- Steps along the boundary lead back to where they start. -/
theorem reflTransGen_boundaryStep_symm (hG : G.HasNoEar) {a b : F × Fin 3}
    (h : Relation.ReflTransGen G.BoundaryStep a b) :
    Relation.ReflTransGen G.BoundaryStep b a := by
  induction h with
  | refl => exact .refl
  | @tail x b _ hxb ih =>
    refine Relation.ReflTransGen.trans ?_ ih
    let S := {y // Relation.ReflTransGen G.BoundaryStep b y}
    have hsucc : ∀ y : S, ∃ z : S, G.BoundaryStep y.1 z.1 := by
      intro ⟨y, hy⟩
      have hy' : ¬G.IsBoundarySide (nextSide y) := by
        have key : ∀ {u v}, G.BoundaryStep u v → ¬G.IsBoundarySide (nextSide v) := fun huv => by
          rcases huv.2 with ⟨-, h⟩ | h <;> exact (not_isBoundarySide_of_nextCorner h).1
        rcases hy.cases_tail with rfl | ⟨w, -, hw⟩
        exacts [key hxb, key hw]
      by_cases hl : G.IsBoundarySide y
      · obtain ⟨d, hd⟩ := exists_nextCorner (G := G) (k := prevSide y)
          fun h => hG _ h (by rwa [nextSide_prevSide])
        exact ⟨⟨d, hy.tail ⟨hy', .inl ⟨hl, hd⟩⟩⟩, hy', .inl ⟨hl, hd⟩⟩
      · obtain ⟨d, hd⟩ := exists_nextCorner hl
        exact ⟨⟨d, hy.tail ⟨hy', .inr hd⟩⟩, hy', .inr hd⟩
    choose next hnext using hsucc
    have hinj : Function.Injective next := fun y z hyz =>
      Subtype.ext (boundaryStep_leftUnique (hnext y) (hyz ▸ hnext z))
    obtain ⟨y, hy⟩ := (Finite.injective_iff_surjective.1 hinj) ⟨b, .refl⟩
    have := hnext y
    rw [hy] at this
    exact boundaryStep_leftUnique this hxb ▸ y.2

/-- **Without a strand parallel to the boundary there is a hug.** -/
theorem exists_isHug (hG : G.HasNoEar) {c : F × Fin 3 → ℕ}
    (hc : G.IsCornerData fun k => (c k : ℤ)) (hchain : ¬G.HasBoundaryChain c) :
    ∃ H, G.IsHug c H := by
  classical
  have := Fintype.ofFinite F
  let Φ : (F × Fin 3 → ℕ) → F × Fin 3 → ℕ := fun H d =>
    if h : ∃ k, G.NextCorner k d then G.hugOut c H h.choose else 0
  have hΦ : ∀ H k d, G.NextCorner k d → Φ H d = G.hugOut c H k := fun H k d h => by
    have he : ∃ k, G.NextCorner k d := ⟨k, h⟩
    simp only [Φ, dif_pos he, G.nextCorner_leftUnique he.choose_spec h]
  let P : (F × Fin 3 → ℕ) → Prop := fun H => ∀ k, 0 < H k →
    G.IsCarried c k ∧ H k ≤ c k + c (nextSide k)
  have hlast : ∀ H, P H → ∀ l, G.IsBoundarySide l →
      H l ≤ c (nextSide l) ∧ (c l = 0 ∨ H l = 0) := by
    intro H hH l hl
    rcases Nat.eq_zero_or_pos (H l) with h | h
    · simp [h]
    have : c l = 0 := Nat.eq_zero_of_not_pos fun hcl => hchain ⟨l, hl, hcl, (hH l h).1⟩
    have := (hH l h).2
    omega
  have hP : ∀ H, P H → P (Φ H) := by
    intro H hH d hd
    by_cases he : ∃ k, G.NextCorner k d
    swap
    · exact absurd hd (by rw [show Φ H d = 0 from dif_neg he]; exact lt_irrefl 0)
    obtain ⟨k, hk⟩ := he
    have hT := IsHug.sideTotal_eq hc hk
    simp only [sideTotal, prevSide_nextSide] at hT
    rw [hΦ H k d hk, hugOut] at hd ⊢
    have hkb := (not_isBoundarySide_of_nextCorner hk).2
    split_ifs at hd ⊢ with hf
    · obtain ⟨hle, hz⟩ := hlast H hH _ hf
      rw [nextSide_nextSide] at hle
      refine ⟨?_, by omega⟩
      rcases Nat.eq_zero_or_pos (c k) with hck | hck
      · obtain ⟨r, e, hr, hcr, he, hpath⟩ := (hH (nextSide k) (by omega)).1
        refine ⟨r, e, hr, hcr, he, hpath.tail ⟨⟨hG _ hf, .inl ⟨hf, ?_⟩⟩, ?_, absurd hf⟩⟩
        · rwa [prevSide_nextSide]
        · rw [nextSide_nextSide]
          exact fun _ => ⟨by omega, by omega⟩
      · exact ⟨k, d, hf, hck, hk, .refl⟩
    · refine ⟨?_, by omega⟩
      obtain ⟨r, e, hr, hcr, he, hpath⟩ := (hH k (by omega)).1
      exact ⟨r, e, hr, hcr, he, hpath.tail ⟨⟨hf, .inr hk⟩, fun h => absurd h hkb, fun _ => by
        omega⟩⟩
  let it : ℕ → F × Fin 3 → ℕ := fun n => Φ^[n] 0
  have hit : ∀ n, P (it n) := fun n => by
    induction n with
    | zero => intro k hk; simp [it] at hk
    | succ n ih => simpa only [it, Function.iterate_succ_apply'] using hP _ ih
  have hmono : ∀ n k, it n k ≤ it (n + 1) k := fun n => by
    induction n with
    | zero => intro k; simp [it]
    | succ n ih =>
      intro d
      simp only [it, Function.iterate_succ_apply'] at ih ⊢
      by_cases he : ∃ k, G.NextCorner k d
      · rw [hΦ _ _ d he.choose_spec, hΦ _ _ d he.choose_spec, hugOut, hugOut]
        split_ifs
        · exact Nat.add_le_add_left (ih _) _
        · exact min_le_min_right _ (ih _)
      · rw [show Φ (Φ^[n] 0) d = 0 from dif_neg he]
        exact Nat.zero_le _
  obtain ⟨n, hn⟩ : ∃ n, it (n + 1) = it n := by
    by_contra! hne
    have hlt : ∀ n, n ≤ ∑ k, it n k := fun n => by
      induction n with
      | zero => exact Nat.zero_le _
      | succ n ih =>
        obtain ⟨k, hk⟩ := Function.ne_iff.1 (hne n)
        have := Finset.sum_lt_sum (fun k _ => hmono n k)
          ⟨k, Finset.mem_univ k, lt_of_le_of_ne (hmono n k) hk.symm⟩
        omega
    have := hlt (∑ k, (c k + c (nextSide k)) + 1)
    have : ∑ k, it (∑ k, (c k + c (nextSide k)) + 1) k ≤ ∑ k, (c k + c (nextSide k)) :=
      Finset.sum_le_sum fun k _ => by
        rcases Nat.eq_zero_or_pos (it (∑ k, (c k + c (nextSide k)) + 1) k) with h | h
        exacts [h ▸ Nat.zero_le _, (hit _ k h).2]
    omega
  have hfix : Φ (it n) = it n := by simpa only [it, Function.iterate_succ_apply'] using hn
  refine ⟨it n, fun k hk => ?_, fun k d h => ?_, fun k hk => (hlast _ (hit n) k hk).1,
    fun k hk => (hlast _ (hit n) k hk).2, fun k hk => ?_⟩
  · rw [← hfix]
    exact dif_neg fun ⟨j, hj⟩ => (not_isBoundarySide_of_nextCorner hj).1 hk
  · rw [← hΦ _ k d h, hfix]
  · obtain ⟨r, d, hr, hcr, hd, hpath⟩ := (hit n k hk).1
    have hl : G.BoundaryStep (nextSide r) d :=
      ⟨hG _ hr, .inl ⟨hr, by rwa [prevSide_nextSide]⟩⟩
    refine ⟨nextSide r, reflTransGen_boundaryStep_symm hG (Relation.ReflTransGen.head hl ?_), hr,
      by rw [prevSide_nextSide]; omega⟩
    exact Relation.ReflTransGen.mono (fun {_ _} (h : G.CarryStep c _ _) => h.1) _ _ hpath

/-- The values of the signed state on the two sides of an edge agree. -/
theorem IsHug.signedExponent_side {c H : F × Fin 3 → ℕ} (hH : G.IsHug c H)
    (hc : G.IsCornerData fun k => (c k : ℤ)) (h : F × Fin 3) :
    G.signedExponent c H (G.side h.1 h.2) = G.signedSide c H h := by
  have key : ∀ a b : F × Fin 3, G.side a.1 a.2 = G.side b.1 b.2 → a ≠ b →
      G.signedSide c H a = G.signedSide c H b := fun a b he hne => by
    have hab : G.NextCorner b (prevSide a) := by
      have ha := nextSide_prevSide a
      exact ⟨(congrArg (fun p : F × Fin 3 => G.side p.1 p.2) ha).trans he, ha.trans_ne hne⟩
    have h₁ := IsHug.sideTotal_eq hc hab
    have h₂ := hH.sideHug_eq hab
    rw [nextSide_prevSide] at h₁ h₂
    simp only [signedSide, if_neg (not_isBoundarySide_of_side_eq he hne),
      if_neg (not_isBoundarySide_of_side_eq he.symm hne.symm), h₁, h₂]
  rcases eq_or_ne (G.exists_side_eq (G.side h.1 h.2)).choose h with e | e
  · rw [signedExponent, e]
  · exact key _ _ (G.exists_side_eq (G.side h.1 h.2)).choose_spec e

/-- The signed exponent is balanced. -/
theorem IsHug.isBalanced_signedExponent {c H : F × Fin 3 → ℕ} (hH : G.IsHug c H)
    (hc : G.IsCornerData fun k => (c k : ℤ)) : G.IsBalanced (G.signedExponent c H) := fun f => by
  have hpar : ∀ h, ∃ z, G.signedSide c H h = sideTotal c h + 2 * z := fun h => by
    unfold signedSide
    split_ifs
    exacts [⟨0, by ring⟩, ⟨-min (sideTotal c h) (G.sideHug c H h), by ring⟩]
  obtain ⟨z₀, h₀⟩ := hpar (f, 0)
  obtain ⟨z₁, h₁⟩ := hpar (f, 1)
  obtain ⟨z₂, h₂⟩ := hpar (f, 2)
  rw [hH.signedExponent_side hc (f, 0), hH.signedExponent_side hc (f, 1),
    hH.signedExponent_side hc (f, 2), h₀, h₁, h₂]
  simp only [sideTotal, prevSide, show (0 : Fin 3) + 2 = 2 by decide,
    show (1 : Fin 3) + 2 = 0 by decide, show (2 : Fin 3) + 2 = 1 by decide]
  exact ⟨c (f, 0) + c (f, 1) + c (f, 2) + z₀ + z₁ + z₂, by ring⟩

/-- The corner coordinates of the signed exponent vanish at the first corners. -/
theorem IsHug.corner_signedExponent {c H : F × Fin 3 → ℕ} (hG : G.HasNoEar) (hH : G.IsHug c H)
    (hc : G.IsCornerData fun k => (c k : ℤ)) {k : F × Fin 3}
    (hk : G.IsBoundarySide (nextSide k)) : G.corner (G.signedExponent c H) k = 0 := by
  have h := two_mul_corner (hH.isBalanced_signedExponent hc) k
  rw [hH.signedExponent_side hc, hH.signedExponent_side hc, hH.signedExponent_side hc] at h
  have := hH.signedSide_first hG hk
  rw [prevSide_nextSide, nextSide_nextSide] at this
  omega

/-- **The exponent of the signed state determines the colouring.** -/
theorem IsHug.eq_of_signedExponent_eq {c H c' H' : F × Fin 3 → ℕ} (hG : G.HasNoEar)
    (hH : G.IsHug c H) (hH' : G.IsHug c' H') (hc : G.IsCornerData fun k => (c k : ℤ))
    (hc' : G.IsCornerData fun k => (c' k : ℤ))
    (he : G.signedExponent c H = G.signedExponent c' H') : c = c' :=
  eq_of_signedSide_eq hG hH hH' hc hc' fun h => by
    rw [← hH.signedExponent_side hc, ← hH'.signedExponent_side hc', he]

/-- **A colouring has one hug.** -/
theorem IsHug.unique (hG : G.HasNoEar) {c H H' : F × Fin 3 → ℕ} (hH : G.IsHug c H)
    (hH' : G.IsHug c H') : H = H' := by
  suffices ∀ {H H' : F × Fin 3 → ℕ}, G.IsHug c H → G.IsHug c H' → ∀ k, H' k ≤ H k from
    funext fun k => le_antisymm (this hH' hH k) (this hH hH' k)
  intro H H' hH hH' k₀
  by_contra! hlt
  have := Fintype.ofFinite F
  obtain ⟨k₁, -, hmax⟩ := Finset.univ.exists_max_image (fun k => (H' k : ℤ) - H k)
    ⟨k₀, Finset.mem_univ _⟩
  set D := (H' k₁ : ℤ) - H k₁ with hD
  obtain ⟨k, hk, hmin⟩ := (Finset.univ.filter fun k => (H' k : ℤ) - H k = D).exists_min_image H'
    ⟨k₁, by simp [hD]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
  have hDpos : 0 < D := by have := hmax k₀ (Finset.mem_univ _); omega
  have hback : ∀ a b, G.BoundaryStep a b → (H' b : ℤ) - H b = D → H' b = H' k →
      (H' a : ℤ) - H a = D ∧ H' a = H' k ∧ (G.IsBoundarySide a → c (prevSide a) = 0) := by
    intro a b hab hbD hbk
    have hle := hmax a (Finset.mem_univ _)
    rcases hab.2 with ⟨hl, h⟩ | h
    · have h1 := hH.step _ _ h
      have h2 := hH'.step _ _ h
      rw [hugOut, if_pos (by rwa [nextSide_prevSide]), nextSide_prevSide] at h1 h2
      have ha : (H' a : ℤ) - H a = D := by omega
      have := hmin a (by simp [ha])
      exact ⟨ha, by omega, fun _ => by omega⟩
    · have h1 := hH.step _ _ h
      have h2 := hH'.step _ _ h
      rw [hugOut, if_neg hab.1] at h1 h2
      have ha : (H' a : ℤ) - H a = D := by omega
      have := hmin a (by simp [ha])
      exact ⟨ha, by omega, fun hl => absurd hl (not_isBoundarySide_of_nextCorner h).2⟩
  have hpath : ∀ a, Relation.ReflTransGen G.BoundaryStep a k →
      (H' a : ℤ) - H a = D ∧ H' a = H' k := fun a ha => by
    induction ha using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨hk, rfl⟩
    | head hab _ ih => exact ⟨(hback _ _ hab ih.1 ih.2).1, (hback _ _ hab ih.1 ih.2).2.1⟩
  obtain ⟨l, hkl, hl, hn⟩ := hH'.grounded k (by omega)
  obtain ⟨hlD, hlk⟩ := hpath l (reflTransGen_boundaryStep_symm hG hkl)
  obtain ⟨d, hd⟩ := exists_nextCorner (G := G) (k := prevSide l)
    fun h => hG _ h (by rwa [nextSide_prevSide])
  have hstep : G.BoundaryStep l d := ⟨hG _ hl, .inl ⟨hl, hd⟩⟩
  obtain ⟨hdD, hdk⟩ := hpath d (reflTransGen_boundaryStep_symm hG (hkl.tail hstep))
  have h0 := (hback l d hstep hdD hdk).2.2 hl
  have := hH'.reduced l hl
  omega

end Canon.TriangleGluing
