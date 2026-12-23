import Canon.Geometry.Manifold.Teichmuller.Shear
import Canon.Skein.Cluster.Ensemble.ModularGroup
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.GroupTheory.GroupAction.Quotient

noncomputable section

open CategoryTheory

namespace HigherTeichmuller

variable (G : Type*) [Group G]

abbrev flagConfigurations (H : Subgroup G) (n : ℕ) : Type _ :=
  MulAction.orbitRel.Quotient G (Fin n → G ⧸ H)

variable {G} in
def flagConfigurationProjection {U B : Subgroup G} (hUB : U ≤ B) (n : ℕ) :
    flagConfigurations G U n → flagConfigurations G B n :=
  Quotient.map' (fun x => Subgroup.quotientMapOfLE hUB ∘ x) fun x y ⟨g, hg⟩ => ⟨g, by
    subst hg; funext k
    show g • Subgroup.quotientMapOfLE hUB (y k) = Subgroup.quotientMapOfLE hUB (g • y k)
    induction y k using QuotientGroup.induction_on with | H a => rfl⟩

end HigherTeichmuller

namespace CombinatorialTriangulation

abbrev SubdivisionPoint (m : ℕ) : Type := {p : Fin (m + 1) × Fin (m + 1) // (p.1 : ℕ) + p.2 ≤ m}

def SubdivisionPoint.coord {m : ℕ} (p : SubdivisionPoint m) : Fin 3 → ℕ :=
  ![p.1.1, p.1.2, m - p.1.1 - p.1.2]

variable (Δ : CombinatorialTriangulation) (m : ℕ)

instance instDecidablePredIsInteriorEdge : DecidablePred Δ.IsInteriorEdge := fun e =>
  decidable_of_iff (Fintype.card {p : Δ.Face × Fin 3 // Δ.side p.1 p.2 = e} = 2)
    (by rw [IsInteriorEdge, Nat.card_eq_fintype_card])

abbrev FockGoncharovIndex : Type :=
  {e // Δ.IsInteriorEdge e} × Fin (m - 1) ⊕
    Δ.Face × {p : SubdivisionPoint m // ∀ k, p.coord k ≠ 0}

def baseSide (e : Δ.Edge) : Δ.Face × Fin 3 :=
  (Classical.choice (Nat.card_pos_iff.1 (by
    have h := Δ.card_side e
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    omega)).1 : {p : Δ.Face × Fin 3 // Δ.side p.1 p.2 = e}).1

open Classical in
def sidePoint (f : Δ.Face) (k : Fin 3) (t : ℕ) : Option (Δ.FockGoncharovIndex m) :=
  let t' := if (f, k) = Δ.baseSide (Δ.side f k) then t else m - t
  if h : Δ.IsInteriorEdge (Δ.side f k) ∧ 0 < t' ∧ t' < m then
    some (.inl (⟨Δ.side f k, h.1⟩, ⟨t' - 1, by omega⟩))
  else none

def pointLabel (f : Δ.Face) (p : SubdivisionPoint m) : Option (Δ.FockGoncharovIndex m) :=
  if p.coord 2 = 0 then Δ.sidePoint m f 0 (p.coord 1)
  else if p.coord 0 = 0 then Δ.sidePoint m f 1 (p.coord 2)
  else if p.coord 1 = 0 then Δ.sidePoint m f 2 (p.coord 0)
  else if h : ∀ k, p.coord k ≠ 0 then some (.inr (f, ⟨p, h⟩)) else none

variable [DecidableEq Δ.Face]

def fgArrowCount (a b : Δ.FockGoncharovIndex m) : ℕ :=
  ∑ f : Δ.Face, ∑ p : SubdivisionPoint m, ∑ q : SubdivisionPoint m, ∑ k : Fin 3,
    if p.coord k = q.coord k + 1 ∧ q.coord (k + 1) = p.coord (k + 1) + 1 ∧
      p.coord (k + 2) = q.coord (k + 2) ∧ p.coord (k + 2) ≠ 0 ∧
      (Δ.pointLabel m f p).any (· == a) ∧ (Δ.pointLabel m f q).any (· == b) then 1 else 0

def fockGoncharovFeed : ClusterAlgebra.Feed (Δ.FockGoncharovIndex m) where
  ε := Matrix.of fun a b => (Δ.fgArrowCount m a b : ℤ) - Δ.fgArrowCount m b a
  d _ := 1
  d_pos _ := one_pos
  skew _ _ := by simp only [Matrix.of_apply, mul_one, neg_sub]

end CombinatorialTriangulation

namespace ComplementaryLemmas.TriangulationFlip

open CombinatorialTriangulation

variable {m : ℕ}

theorem sum_rotate (i : Fin 3) (x : Fin 3 → ℕ) :
    x (0 - i) + x (1 - i) + x (2 - i) = x 0 + x 1 + x 2 := by
  fin_cases i
  · rfl
  · change x 2 + x 0 + x 1 = _; omega
  · change x 1 + x 2 + x 0 = _; omega

/-- The point of the `m`-subdivided triangle that has the coordinate `x k` at the corner
`i + k`. -/
def pointAt (i : Fin 3) (x : Fin 3 → ℕ) (h : x 0 + x 1 + x 2 = m) : SubdivisionPoint m :=
  have hx := (sum_rotate i x).trans h
  ⟨(⟨x (0 - i), by omega⟩, ⟨x (1 - i), by omega⟩), by dsimp only; omega⟩

theorem coord_pointAt (i : Fin 3) (x : Fin 3 → ℕ) (h : x 0 + x 1 + x 2 = m) (k : Fin 3) :
    (pointAt i x h).coord k = x (k - i) := by
  have hx := (sum_rotate i x).trans h
  fin_cases k
  · rfl
  · rfl
  · change m - x (0 - i) - x (1 - i) = x (2 - i); omega

theorem sum_coord (p : SubdivisionPoint m) (i : Fin 3) :
    p.coord i + p.coord (i + 1) + p.coord (i + 2) = m := by
  have h := p.2
  have h0 : p.coord 0 = p.1.1 := rfl
  have h1 : p.coord 1 = p.1.2 := rfl
  have h2 : p.coord 2 = m - p.1.1 - p.1.2 := rfl
  fin_cases i
  · change p.coord 0 + p.coord 1 + p.coord 2 = m; omega
  · change p.coord 1 + p.coord 2 + p.coord 0 = m; omega
  · change p.coord 2 + p.coord 0 + p.coord 1 = m; omega

theorem ext_coord {p q : SubdivisionPoint m} (i : Fin 3) (h0 : p.coord i = q.coord i)
    (h1 : p.coord (i + 1) = q.coord (i + 1)) (h2 : p.coord (i + 2) = q.coord (i + 2)) :
    p = q := by
  have h (k : Fin 3) : p.coord k = q.coord k := by
    have hk : ∀ k i : Fin 3, k = i ∨ k = i + 1 ∨ k = i + 2 := by decide
    obtain rfl | rfl | rfl := hk k i
    exacts [h0, h1, h2]
  exact Subtype.ext (Prod.ext (Fin.ext (h 0)) (Fin.ext (h 1)))

variable (Δ : CombinatorialTriangulation) (m)

theorem isInteriorEdge_side {f g : Δ.Face} {i j : Fin 3} (hfg : f ≠ g)
    (he : Δ.side f i = Δ.side g j) : Δ.IsInteriorEdge (Δ.side f i) := by
  have h := Δ.card_side (Δ.side f i)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  have h2 : 1 < Nat.card {p : Δ.Face × Fin 3 // Δ.side p.1 p.2 = Δ.side f i} :=
    Finite.one_lt_card_iff_nontrivial.2 ⟨⟨⟨(f, i), rfl⟩, ⟨(g, j), he.symm⟩,
      fun h => hfg (congrArg (fun p => p.1.1) h)⟩⟩
  exact h.resolve_left h2.ne'

variable [DecidableEq Δ.Face]

theorem isInteriorEdge_flip_iff (f g : Δ.Face) (i j : Fin 3) (e : Δ.Edge) :
    Δ.IsInteriorEdge e ↔ (Δ.flip f g i j).IsInteriorEdge e := by
  unfold IsInteriorEdge
  rw [← Nat.card_congr ((Δ.flipSides f g i j).subtypeEquiv
    (p := fun a => Δ.side (Δ.flipSides f g i j a).1 (Δ.flipSides f g i j a).2 = e)
    (q := fun b => Δ.side b.1 b.2 = e) fun _ => Iff.rfl)]
  rfl

open Classical in
/-- Where the mutations of a flip take a point of the two triangles at the diagonal. The triangles
`f` and `g`, glued along the side `i` of `f` and the side `j` of `g`, form a quadrilateral; `a` and
`c` are the coordinates of the point at the ends of the diagonal, the corners `i` and `i + 1` of
`f`, `b` that at the third corner of `f` and `d` that at the third corner of `g`, so that `b` or
`d` is `0`. The point goes to the point of the flipped triangulation with the coordinates
`a - n`, `b + n`, `c - n`, `d + n`, where `n` is the smaller one of `a` and `c`. -/
def place (f g : Δ.Face) (i j : Fin 3) (hE : Δ.IsInteriorEdge (Δ.side f i)) (a b c d : ℕ)
    (h : a + b + c + d = m) (ha : 0 < a) (hc : 0 < c) :
    (Δ.flip f g i j).FockGoncharovIndex m :=
  if hca : c < a then .inr (f, ⟨pointAt i ![d + c, b + c, a - c] (by
      change d + c + (b + c) + (a - c) = m; omega), fun k => by
      rw [coord_pointAt]
      generalize k - i = l
      fin_cases l <;> dsimp <;> omega⟩)
  else if hac : a < c then .inr (g, ⟨pointAt j ![b + a, d + a, c - a] (by
      change b + a + (d + a) + (c - a) = m; omega), fun k => by
      rw [coord_pointAt]
      generalize k - j = l
      fin_cases l <;> dsimp <;> omega⟩)
  else .inl (⟨Δ.side f i, (isInteriorEdge_flip_iff Δ f g i j _).1 hE⟩,
    ⟨(if (f, i) = (Δ.flip f g i j).baseSide (Δ.side f i) then b + a else d + a) - 1, by
      split_ifs <;> omega⟩)

open Classical in
/-- The point of the flipped triangulation that a point of the triangulation becomes when the
common side `i` of `f` and `j` of `g` is flipped. In these two triangles and on the diagonal it is
given by `place`; everywhere else the point stays where it is. On an edge other than the diagonal
this means that its number is kept if both triangulations count the points of the edge from the
same end, and that the numbers are reversed if they do not. -/
def index {f g : Δ.Face} {i j : Fin 3} (hfg : f ≠ g) (he : Δ.side f i = Δ.side g j) :
    Δ.FockGoncharovIndex m → (Δ.flip f g i j).FockGoncharovIndex m
  | .inl (e, t) =>
    if e.1 = Δ.side f i then
      if (f, i) = Δ.baseSide (Δ.side f i) then
        place m Δ f g i j (isInteriorEdge_side Δ hfg he) (m - (t + 1)) 0 (t + 1) 0
          (by omega) (by omega) (by omega)
      else place m Δ f g i j (isInteriorEdge_side Δ hfg he) (t + 1) 0 (m - (t + 1)) 0
          (by omega) (by omega) (by omega)
    else .inl (⟨e.1, (isInteriorEdge_flip_iff Δ f g i j _).1 e.2⟩,
      (if Δ.flipSides f g i j ((Δ.flip f g i j).baseSide e.1) = Δ.baseSide e.1
        then Equiv.refl _ else Fin.revPerm) t)
  | .inr (h, p) =>
    if h = f then place m Δ f g i j (isInteriorEdge_side Δ hfg he) (p.1.coord i)
      (p.1.coord (i + 2)) (p.1.coord (i + 1)) 0 (by have := sum_coord p.1 i; omega)
      (Nat.pos_of_ne_zero (p.2 _)) (Nat.pos_of_ne_zero (p.2 _))
    else if h = g then place m Δ f g i j (isInteriorEdge_side Δ hfg he) (p.1.coord (j + 1))
      0 (p.1.coord j) (p.1.coord (j + 2)) (by have := sum_coord p.1 j; omega)
      (Nat.pos_of_ne_zero (p.2 _)) (Nat.pos_of_ne_zero (p.2 _))
    else .inr (h, p)

theorem place_injective {f g : Δ.Face} {i j : Fin 3} (hfg : f ≠ g)
    {hE : Δ.IsInteriorEdge (Δ.side f i)} {a b c d a' b' c' d' : ℕ} {h : a + b + c + d = m}
    {ha : 0 < a} {hc : 0 < c} {h' : a' + b' + c' + d' = m} {ha' : 0 < a'} {hc' : 0 < c'}
    (hbd : b = 0 ∨ d = 0) (hbd' : b' = 0 ∨ d' = 0)
    (hh : place m Δ f g i j hE a b c d h ha hc = place m Δ f g i j hE a' b' c' d' h' ha' hc') :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  unfold place at hh
  rcases lt_trichotomy c a with h1 | h1 | h1 <;> rcases lt_trichotomy c' a' with h2 | h2 | h2
  · rw [dif_pos h1, dif_pos h2] at hh
    have := fun k => congrFun (congrArg (fun p => p.1.coord)
      (Prod.ext_iff.1 (Sum.inr_injective hh)).2) (k + i)
    simp only [coord_pointAt, add_sub_cancel_right] at this
    have e0 := this 0
    have e1 := this 1
    have e2 := this 2
    dsimp at e0 e1 e2
    omega
  · rw [dif_pos h1, dif_neg h2.not_lt, dif_neg h2.not_gt] at hh
    exact absurd hh Sum.inr_ne_inl
  · rw [dif_pos h1, dif_neg h2.not_gt, dif_pos h2] at hh
    exact absurd (Prod.ext_iff.1 (Sum.inr_injective hh)).1 hfg
  · rw [dif_pos h2, dif_neg h1.not_lt, dif_neg h1.not_gt] at hh
    exact absurd hh Sum.inl_ne_inr
  · rw [dif_neg h1.not_lt, dif_neg h1.not_gt, dif_neg h2.not_lt, dif_neg h2.not_gt] at hh
    have := Fin.ext_iff.1 (Prod.ext_iff.1 (Sum.inl_injective hh)).2
    dsimp only at this
    split_ifs at this <;> omega
  · rw [dif_neg h1.not_lt, dif_neg h1.not_gt, dif_neg h2.not_gt, dif_pos h2] at hh
    exact absurd hh Sum.inl_ne_inr
  · rw [dif_pos h2, dif_neg h1.not_gt, dif_pos h1] at hh
    exact absurd (Prod.ext_iff.1 (Sum.inr_injective hh)).1 hfg.symm
  · rw [dif_neg h1.not_gt, dif_pos h1, dif_neg h2.not_lt, dif_neg h2.not_gt] at hh
    exact absurd hh Sum.inr_ne_inl
  · rw [dif_neg h1.not_gt, dif_pos h1, dif_neg h2.not_gt, dif_pos h2] at hh
    have := fun k => congrFun (congrArg (fun p => p.1.coord)
      (Prod.ext_iff.1 (Sum.inr_injective hh)).2) (k + j)
    simp only [coord_pointAt, add_sub_cancel_right] at this
    have e0 := this 0
    have e1 := this 1
    have e2 := this 2
    dsimp at e0 e1 e2
    omega

theorem place_ne_inl {f g : Δ.Face} {i j : Fin 3} {hE : Δ.IsInteriorEdge (Δ.side f i)}
    {a b c d : ℕ} {h : a + b + c + d = m} {ha : 0 < a} {hc : 0 < c} {e}
    (he : e.1.1 ≠ Δ.side f i) : place m Δ f g i j hE a b c d h ha hc ≠ .inl e := by
  unfold place
  split_ifs
  · exact Sum.inr_ne_inl
  · exact Sum.inr_ne_inl
  · exact fun h => he (congrArg (fun p => p.1.1) (Sum.inl_injective h)).symm
  · exact fun h => he (congrArg (fun p => p.1.1) (Sum.inl_injective h)).symm

theorem place_ne_inr {f g : Δ.Face} {i j : Fin 3} {hE : Δ.IsInteriorEdge (Δ.side f i)}
    {a b c d : ℕ} {h : a + b + c + d = m} {ha : 0 < a} {hc : 0 < c} {p} (hf : p.1 ≠ f)
    (hg : p.1 ≠ g) : place m Δ f g i j hE a b c d h ha hc ≠ .inr p := by
  unfold place
  split_ifs
  · exact fun h => hf (congrArg (fun p => p.1) (Sum.inr_injective h)).symm
  · exact fun h => hg (congrArg (fun p => p.1) (Sum.inr_injective h)).symm
  · exact Sum.inl_ne_inr
  · exact Sum.inl_ne_inr

theorem index_inl_ne_inr {f g : Δ.Face} {i j : Fin 3} (hfg : f ≠ g)
    (he : Δ.side f i = Δ.side g j) (e) (t : Fin (m - 1)) (h) (p) :
    index m Δ hfg he (.inl (e, t)) ≠ index m Δ hfg he (.inr (h, p)) := by
  intro hxy
  simp only [index] at hxy
  by_cases h1 : e.1 = Δ.side f i <;> by_cases h2 : h = f
  · rw [if_pos h1, if_pos h2] at hxy
    split_ifs at hxy <;>
      exact p.2 _ (place_injective m Δ hfg (.inl rfl) (.inr rfl) hxy).2.1.symm
  · rw [if_pos h1, if_neg h2] at hxy
    by_cases h3 : h = g
    · rw [if_pos h3] at hxy
      split_ifs at hxy <;>
        exact p.2 _ (place_injective m Δ hfg (.inl rfl) (.inl rfl) hxy).2.2.2.symm
    · rw [if_neg h3] at hxy
      split_ifs at hxy <;> exact place_ne_inr m Δ h2 h3 hxy
  · rw [if_neg h1, if_pos h2] at hxy
    exact place_ne_inl m Δ h1 hxy.symm
  · rw [if_neg h1, if_neg h2] at hxy
    by_cases h3 : h = g
    · rw [if_pos h3] at hxy
      exact place_ne_inl m Δ h1 hxy.symm
    · rw [if_neg h3] at hxy
      exact Sum.inl_ne_inr hxy

theorem index_injective {f g : Δ.Face} {i j : Fin 3} (hfg : f ≠ g)
    (he : Δ.side f i = Δ.side g j) : Function.Injective (index m Δ hfg he) := by
  rintro (⟨e, t⟩ | ⟨h, p⟩) (⟨e', t'⟩ | ⟨h', p'⟩) hxy
  · by_cases h1 : e.1 = Δ.side f i <;> by_cases h2 : e'.1 = Δ.side f i
    · obtain rfl : e = e' := Subtype.ext (h1.trans h2.symm)
      simp only [index, if_pos h1] at hxy
      split_ifs at hxy with h3
      · have := (place_injective m Δ hfg (.inl rfl) (.inl rfl) hxy).2.2.1
        rw [Fin.ext (Nat.succ_injective this)]
      · have := (place_injective m Δ hfg (.inl rfl) (.inl rfl) hxy).1
        rw [Fin.ext (Nat.succ_injective this)]
    · simp only [index, if_pos h1, if_neg h2] at hxy
      split_ifs at hxy <;> exact absurd hxy (place_ne_inl m Δ h2)
    · simp only [index, if_neg h1, if_pos h2] at hxy
      split_ifs at hxy <;> exact absurd hxy.symm (place_ne_inl m Δ h1)
    · simp only [index, if_neg h1, if_neg h2] at hxy
      have h3 := Prod.ext_iff.1 (Sum.inl_injective hxy)
      obtain rfl : e = e' := Subtype.ext (congrArg
        (fun z : {e // (Δ.flip f g i j).IsInteriorEdge e} => z.1) h3.1)
      rw [Equiv.injective _ h3.2]
  · exact absurd hxy (index_inl_ne_inr m Δ hfg he e t h' p')
  · exact absurd hxy.symm (index_inl_ne_inr m Δ hfg he e' t' h p)
  · simp only [index] at hxy
    by_cases h1 : h = f <;> by_cases h2 : h' = f
    · subst h1 h2
      rw [if_pos rfl, if_pos rfl] at hxy
      obtain ⟨e0, e1, e2, -⟩ := place_injective m Δ hfg (.inr rfl) (.inr rfl) hxy
      rw [Subtype.ext (ext_coord i e0 e2 e1)]
    · rw [if_pos h1, if_neg h2] at hxy
      by_cases h3 : h' = g
      · rw [if_pos h3] at hxy
        exact absurd (place_injective m Δ hfg (.inr rfl) (.inl rfl) hxy).2.1 (p.2 _)
      · rw [if_neg h3] at hxy
        exact absurd hxy (place_ne_inr m Δ h2 h3)
    · rw [if_neg h1, if_pos h2] at hxy
      by_cases h3 : h = g
      · rw [if_pos h3] at hxy
        exact absurd (place_injective m Δ hfg (.inl rfl) (.inr rfl) hxy).2.1.symm (p'.2 _)
      · rw [if_neg h3] at hxy
        exact absurd hxy.symm (place_ne_inr m Δ h1 h3)
    · rw [if_neg h1, if_neg h2] at hxy
      by_cases h3 : h = g <;> by_cases h4 : h' = g
      · subst h3 h4
        rw [if_pos rfl, if_pos rfl] at hxy
        obtain ⟨e0, -, e1, e2⟩ := place_injective m Δ hfg (.inl rfl) (.inl rfl) hxy
        rw [Subtype.ext (ext_coord j e1 e0 e2)]
      · rw [if_pos h3, if_neg h4] at hxy
        exact absurd hxy (place_ne_inr m Δ h2 h4)
      · rw [if_neg h3, if_pos h4] at hxy
        exact absurd hxy.symm (place_ne_inr m Δ h1 h3)
      · rw [if_neg h3, if_neg h4] at hxy
        exact congrArg Sum.inr (Sum.inr_injective hxy)

/-- The points of the triangulation and of the flipped one have the same names: an edge and a
number, or a triangle and a point in it. -/
def names (f g : Δ.Face) (i j : Fin 3) :
    Δ.FockGoncharovIndex m ≃ (Δ.flip f g i j).FockGoncharovIndex m :=
  Equiv.sumCongr (Equiv.prodCongr (Equiv.subtypeEquivRight
    (isInteriorEdge_flip_iff Δ f g i j)) (Equiv.refl _)) (Equiv.refl _)

theorem index_bijective {f g : Δ.Face} {i j : Fin 3} (hfg : f ≠ g)
    (he : Δ.side f i = Δ.side g j) : Function.Bijective (index m Δ hfg he) := by
  classical
  exact (Fintype.bijective_iff_injective_and_card _).2
    ⟨index_injective m Δ hfg he, Fintype.card_congr (names m Δ f g i j)⟩

end ComplementaryLemmas.TriangulationFlip

namespace CombinatorialTriangulation

variable (Δ : CombinatorialTriangulation) (m : ℕ) [DecidableEq Δ.Face]

open ComplementaryLemmas.TriangulationFlip in
open Classical in
/-- The bijection between the points of a triangulation and those of the triangulation flipped at
the common side `i` of `f` and `j` of `g`. Points outside the two triangles stay where they are;
the others go where the mutations of the flip take them, see `ComplementaryLemmas.TriangulationFlip.place`.
If `f = g`, or if the two sides are not the same edge, there is no flip, and the names of the
points are kept. -/
def flipIndexEquiv (f g : Δ.Face) (i j : Fin 3) :
    Δ.FockGoncharovIndex m ≃ (Δ.flip f g i j).FockGoncharovIndex m :=
  if h : f ≠ g ∧ Δ.side f i = Δ.side g j then .ofBijective _ (index_bijective m Δ h.1 h.2)
  else names m Δ f g i j

/-- The feed of the flipped triangulation, with its points named after the points of the
triangulation that they come from. -/
def flipFeed (f g : Δ.Face) (i j : Fin 3) : ClusterAlgebra.Feed (Δ.FockGoncharovIndex m) where
  ε := Matrix.of fun a b => ((Δ.flip f g i j).fockGoncharovFeed m).ε
    (Δ.flipIndexEquiv m f g i j a) (Δ.flipIndexEquiv m f g i j b)
  d _ := 1
  d_pos _ := one_pos
  skew _ _ := ((Δ.flip f g i j).fockGoncharovFeed m).skew _ _

/-- The points at which step `k` of a flip mutates, `0 < k < m`: the centres of the squares of the
rectangle with sides `k` and `m - k` inscribed in the quadrilateral of the triangles `f` and `g`,
the side `m - k` lying along the diagonal. A point with the coordinates `a` and `c` at the ends of
the diagonal and `b` at the third corner of its triangle is one of them if `k` exceeds `b`, differs
from it by an odd number, and is less than `2 a + b` and `2 c + b`. -/
def flipStepPoint (f g : Δ.Face) (i j : Fin 3) (k : ℕ) : Δ.FockGoncharovIndex m → Prop
  | .inl (e, t) => e.1 = Δ.side f i ∧ k % 2 = 1 ∧ k < 2 * ((t : ℕ) + 1) ∧
      k < 2 * (m - ((t : ℕ) + 1))
  | .inr (h, p) => ∃ l : Fin 3, (h = f ∧ l = i ∨ h = g ∧ l = j) ∧ p.1.coord (l + 2) < k ∧
      (p.1.coord (l + 2) + k) % 2 = 1 ∧ k < 2 * p.1.coord l + p.1.coord (l + 2) ∧
      k < 2 * p.1.coord (l + 1) + p.1.coord (l + 2)

/-- The feed cluster transformation of the flip at the common side `i` of the triangle `f` and `j`
of the triangle `g`, given by its mutations: there are `m - 1` steps, step `k` mutates once at each
of the points `flipStepPoint`, in any order, and the last feed is that of the flipped triangulation.
The points of the flipped triangulation are named after the points that they come from, as in
`flipIndexEquiv`, so no renaming is left to choose.

See more: standard textbooks
See more: fock-goncharov-moduli-local-systems p.155
Convention: the mutations are those of the second source, `(m ^ 3 - m) / 6` in number; the first counts `(m - 1) ^ 2`, which is the same for `m ≤ 3` only. Near a self-folded triangle they need not lead to the feed of the flipped triangulation, and then there is no such sequence. -/
structure FlipMutationSequence (f g : Δ.Face) (i j : Fin 3) where
  /-- The two triangles are different. -/
  hfg : f ≠ g
  /-- The side `i` of `f` and the side `j` of `g` are the same edge. -/
  he : Δ.side f i = Δ.side g j
  /-- The directions of the mutations, in order. -/
  dirs : List (Δ.FockGoncharovIndex m)
  /-- The directions are those of the steps `1, …, m - 1`, one step after the other. -/
  dirs_fg : ∃ l : Fin (m - 1) → List (Δ.FockGoncharovIndex m), dirs = (List.ofFn l).flatten ∧
    ∀ k, (l k).Nodup ∧ ∀ x, x ∈ l k ↔ Δ.flipStepPoint m f g i j ((k : ℕ) + 1) x
  /-- The mutations lead to the feed of the flipped triangulation. -/
  eq : dirs.foldl ClusterAlgebra.Feed.mutate (Δ.fockGoncharovFeed m) = Δ.flipFeed m f g i j

def _root_.ClusterAlgebra.Feed.mutationPath {I : Type} [Fintype I] [DecidableEq I] :
    (i : ClusterAlgebra.Feed I) → (l : List I) →
      i.ClusterTransformation (l.foldl ClusterAlgebra.Feed.mutate i)
  | _, [] => .nil
  | i, k :: l => Quiver.Path.comp
      (Quiver.Path.nil.cons (ClusterAlgebra.Feed.ClusterStep.mutate i k) :
        i.ClusterTransformation (i.mutate k)) (ClusterAlgebra.Feed.mutationPath (i.mutate k) l)

/-- The mutations of a flip as a path of feeds, from the feed of the triangulation to that of the
flipped one. -/
def FlipMutationSequence.toClusterTransformation {f g : Δ.Face} {i j : Fin 3}
    (c : Δ.FlipMutationSequence m f g i j) :
    (Δ.fockGoncharovFeed m).ClusterTransformation (Δ.flipFeed m f g i j) :=
  cast (congrArg (ClusterAlgebra.Feed.ClusterTransformation (Δ.fockGoncharovFeed m)) c.eq)
    ((Δ.fockGoncharovFeed m).mutationPath c.dirs)

def Labelled (E F : Type) [Fintype E] [DecidableEq E] [Fintype F] : Type :=
  {s : F → Fin 3 → E // ∀ e, Nat.card {p : F × Fin 3 // s p.1 p.2 = e} ∈ [1, 2]}

variable {E F : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]

abbrev Labelled.toTriangulation (s : Labelled E F) : CombinatorialTriangulation :=
  { Edge := E, Face := F, side := s.1, card_side := s.2 }

abbrev FlipDatum (F : Type) : Type := F × F × Fin 3 × Fin 3

abbrev Relabelling (E F : Type) : Type := Equiv.Perm E × Equiv.Perm F × (F → Fin 3)

def Labelled.flip (s : Labelled E F) (x : FlipDatum F) : Labelled E F :=
  ⟨(s.toTriangulation.flip x.1 x.2.1 x.2.2.1 x.2.2.2).side,
    (s.toTriangulation.flip x.1 x.2.1 x.2.2.1 x.2.2.2).card_side⟩

inductive FlipStep : Labelled E F → Labelled E F → Type
  | flip (s : Labelled E F) (x : FlipDatum F) (hfg : x.1 ≠ x.2.1)
      (he : s.1 x.1 x.2.2.1 = s.1 x.2.1 x.2.2.2) : FlipStep s (s.flip x)
  | relabel (s s' : Labelled E F) (a : Relabelling E F)
      (h : ∀ f k, s'.1 (a.2.1 f) (k + a.2.2 f) = a.1 (s.1 f k)) : FlipStep s s'

instance : Quiver (Labelled E F) := ⟨FlipStep⟩

def FlipStep.label {s s' : Labelled E F} : FlipStep s s' → FlipDatum F ⊕ Relabelling E F
  | .flip _ x .. => .inl x
  | .relabel _ _ a _ => .inr a

def flipWord {s : Labelled E F} :
    {s' : Labelled E F} → Quiver.Path s s' → List (FlipDatum F ⊕ Relabelling E F)
  | _, .nil => []
  | _, .cons c e => flipWord c ++ [FlipStep.label e]

def RectangleRelation (w w' : List (FlipDatum F ⊕ Relabelling E F)) : Prop :=
  ∃ x y : FlipDatum F, x.1 ≠ y.1 ∧ x.1 ≠ y.2.1 ∧ x.2.1 ≠ y.1 ∧ x.2.1 ≠ y.2.1 ∧
    w = [.inl x, .inl y] ∧ w' = [.inl y, .inl x]

def PentagonRelation (s : Labelled E F) (w w' : List (FlipDatum F ⊕ Relabelling E F)) : Prop :=
  ∃ (x : Fin 5 → FlipDatum F) (a : Relabelling E F) (P : Finset F) (e₁ e₂ : E),
    P.card = 3 ∧ e₁ ≠ e₂ ∧
    (((P ×ˢ Finset.univ).filter fun p => s.1 p.1 p.2 = e₁).image Prod.fst).card = 2 ∧
    (((P ×ˢ Finset.univ).filter fun p => s.1 p.1 p.2 = e₂).image Prod.fst).card = 2 ∧
    ((P ×ˢ Finset.univ).filter fun p => s.1 p.1 p.2 = e₁).image Prod.fst ≠
      ((P ×ˢ Finset.univ).filter fun p => s.1 p.1 p.2 = e₂).image Prod.fst ∧
    ((P ×ˢ Finset.univ).filter fun p => s.1 p.1 p.2 ≠ e₁ ∧ s.1 p.1 p.2 ≠ e₂).card = 5 ∧
    (∀ k, (x k).1 ∈ P ∧ (x k).2.1 ∈ P) ∧
    (∀ k : Fin 5, (((List.ofFn x).take k).foldl Labelled.flip s).1 (x k).1 (x k).2.2.1 =
      if (k : ℕ) % 2 = 0 then e₁ else e₂) ∧
    a.1 = Equiv.swap e₁ e₂ ∧ (∀ h ∉ P, a.2.1 h = h ∧ a.2.2 h = 0) ∧
    w = List.ofFn (fun k => .inl (x k)) ++ [.inr a] ∧ w' = []

inductive FlipRelation (s : Labelled E F) : List (FlipDatum F ⊕ Relabelling E F) →
    List (FlipDatum F ⊕ Relabelling E F) → Prop
  | relabel_relabel (a b : Relabelling E F) : FlipRelation s [.inr a, .inr b]
      [.inr (b.1 * a.1, b.2.1 * a.2.1, fun f => a.2.2 f + b.2.2 (a.2.1 f))]
  | relabel_flip (a : Relabelling E F) (x : FlipDatum F) : FlipRelation s
      [.inr a, .inl (a.2.1 x.1, a.2.1 x.2.1, x.2.2.1 + a.2.2 x.1, x.2.2.2 + a.2.2 x.2.1)]
      [.inl x, .inr a]
  | flip_flip (x : FlipDatum F) : FlipRelation s [.inl x, .inl x] [.inr (1, Equiv.swap x.1 x.2.1,
      fun h => if h = x.1 then x.2.2.2 - x.2.2.1 else if h = x.2.1 then x.2.2.1 - x.2.2.2 else 0)]
  | rectangle {w w'} : RectangleRelation w w' → FlipRelation s w w'
  | pentagon {w w'} : PentagonRelation s w w' → FlipRelation s w w'

inductive FlipHomRel : HomRel (Quiver.FreeGroupoid (Labelled E F))
  | of {s s' : Labelled E F} (c c' : Quiver.Path s s')
      (h : FlipRelation s (flipWord c) (flipWord c')) :
      FlipHomRel (composePath ((Quiver.FreeGroupoid.of (Labelled E F)).mapPath c))
        (composePath ((Quiver.FreeGroupoid.of (Labelled E F)).mapPath c'))

def FlipGroupoid (E F : Type) [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F] : Type :=
  CategoryTheory.Quotient (FlipHomRel (E := E) (F := F))

instance : Groupoid (FlipGroupoid E F) :=
  inferInstanceAs (Groupoid (CategoryTheory.Quotient (FlipHomRel (E := E) (F := F))))

def FlipGroupoid.of (s : Labelled E F) : FlipGroupoid E F := ⟨(Quiver.FreeGroupoid.of _).obj s⟩

def flipPathHom {s s' : Labelled E F} (c : Quiver.Path s s') :
    FlipGroupoid.of s ⟶ FlipGroupoid.of s' :=
  (CategoryTheory.Quotient.functor FlipHomRel).map
    (composePath ((Quiver.FreeGroupoid.of (Labelled E F)).mapPath c))

def ModularGroupoid (E F : Type) [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
    (X : Type*) [TopologicalSpace X] : Type _ :=
  InducedCategory (FlipGroupoid E F)
    fun s : {s : Labelled E F // Nonempty (s.toTriangulation.IdealRealization X)} =>
      FlipGroupoid.of s.1

instance (X : Type*) [TopologicalSpace X] : Groupoid (ModularGroupoid E F X) :=
  InducedCategory.groupoid _ _

variable (V : Labelled E F → Type*) [∀ s, NormedAddCommGroup (V s)]
  [∀ s, InnerProductSpace ℂ (V s)] [∀ s, CompleteSpace (V s)]

structure FlipConnection where
  step : ∀ {s s' : Labelled E F}, FlipStep s s' → V s ≃ₗᵢ[ℂ] V s'

variable {V}

def FlipConnection.transport (C : FlipConnection V) {s : Labelled E F} :
    {s' : Labelled E F} → Quiver.Path s s' → V s ≃ₗᵢ[ℂ] V s'
  | _, .nil => LinearIsometryEquiv.refl ℂ (V s)
  | _, .cons c e => (C.transport c).trans (C.step e)

def FlipConnection.IsProjectivelyFlat (C : FlipConnection V) : Prop :=
  ∀ {s s' : Labelled E F} (c c' : Quiver.Path s s'), FlipRelation s (flipWord c) (flipWord c') →
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ v, C.transport c v = z • C.transport c' v

end CombinatorialTriangulation
