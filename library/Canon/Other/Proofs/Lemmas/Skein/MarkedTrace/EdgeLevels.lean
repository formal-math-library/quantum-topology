import Canon.Other.Proofs.Lemmas.Skein.NormalColouring.SideColouring
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.Reheight
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.SidePlaces

/-!
# Levels at the crossings with the interior edges

The crossings of a normal diagram with each interior edge get distinct levels by their places on
one of the two sides of the edge, the one of a fixed colour of a two-colouring of the sides. In a
face with a boundary side the arcs between the two other sides keep the order of the levels, for
every diagram with the same shadow.

## Main results

* `Canon.SurfaceGluing.IsNormal.exists_levels`
-/

noncomputable section

open Set
open scoped Manifold

namespace Canon.SurfaceGluing

open Skein TriangleGluing

variable {S : MarkedSurface} {G : SurfaceGluing S} {T : IdealTriangulation S}
  {Tp : ∀ k, IdealTriangulation (G.piece k)} {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges}
  {α : Tangle S.punctured} {β : ∀ k, Tangle (G.piece k).punctured}

/-- Two ends of a piece over one of its edges and over one point of the surface are one. -/
lemma IsNormal.eq_of_proj_eq (h : G.IsNormal Tp α β)
    (hb : ∀ k e, ((Tp k).edge e).IsBoundary) (hG : G.IsCompatible T Tp π) {k : Fin G.numPieces}
    {p q : (β k).End} (he : (Tp k).endEdge (β k) p = (Tp k).endEdge (β k) q)
    (hx : G.proj k ((β k).endPoint p).proj.1 = G.proj k ((β k).endPoint q).proj.1) : p = q := by
  have hmem : ∀ p, G.thickProj k ((β k).endPoint p).proj ∈ α.image := fun p =>
    ⟨_, (h.isPreimage k).subset ((β k).endPoint_mem_support p), rfl⟩
  exact (β k).endPoint_injective (Prod.ext
    (injOn_proj_edge hb hG _ ((Tp k).endEdge_eq_iff.1 he) ((Tp k).endOnEdge_endEdge (β k) q)
      (congrArg Subtype.val hx))
    (congrArg Prod.snd (h.isEmbeddedDiagram.injOn_fst (hmem p) (hmem q) hx) :))

/-- The places of the sides and their levels: each level is read from the side of positive
colour. -/
private lemma exists_placeLevel {E F : Type*} [Fintype F] (Γ : TriangleGluing E F)
    {c : F × Fin 3 → ℕ} {P : Type*} (pt : ∀ l, Fin (sideCount c l) → P) {B : F × Fin 3 → Bool}
    (hB : ∀ h h' : F × Fin 3, Γ.side h'.1 h'.2 = Γ.side h.1 h.2 → h' ≠ h → B h' = !B h)
    (hsum : ∀ l l', Γ.side l.1 l.2 = Γ.side l'.1 l'.2 → sideCount c l = sideCount c l')
    (hglue : ∀ k d, Γ.NextCorner k d → ∀ (p : Fin (sideCount c k))
      (q : Fin (sideCount c (nextSide d))), (p : ℕ) + q + 1 = sideCount c k →
        pt k p = pt (nextSide d) q)
    (hedge : ∀ l p l' p', pt l p = pt l' p' → Γ.side l'.1 l'.2 = Γ.side l.1 l.2)
    (hinj : ∀ l, Function.Injective (pt l)) :
    ∃ (lev : P → ℝ) (D : ℝ), 0 < D ∧ (∀ x, lev x ∈ Ioo (0 : ℝ) (1 / 2)) ∧
      ∀ l, ¬Γ.IsBoundarySide l → ∀ p : Fin (sideCount c l),
        lev (pt l p) * D = if B l then ((p : ℕ) : ℝ) + 1 else (sideCount c l : ℝ) - p := by
  classical
  set N := ∑ l : F × Fin 3, sideCount c l
  have hN : ∀ l, sideCount c l ≤ N := fun l =>
    Finset.single_le_sum (f := sideCount c) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
  set D : ℝ := 2 * ((N : ℝ) + 1) with hD
  have hD0 : 0 < D := by positivity
  let ok : P → (Σ l, Fin (sideCount c l)) → Prop := fun x v =>
    B v.1 = true ∧ ¬Γ.IsBoundarySide v.1 ∧ pt v.1 v.2 = x
  let lev : P → ℝ := fun x => if hx : ∃ v, ok x v then ((hx.choose.2 : ℕ) + 1 : ℝ) / D else 1 / 4
  have hpos : ∀ l, B l = true → ¬Γ.IsBoundarySide l → ∀ p : Fin (sideCount c l),
      lev (pt l p) = ((p : ℕ) + 1 : ℝ) / D := fun l hl hlb p => by
    have hx : ∃ v, ok (pt l p) v := ⟨⟨l, p⟩, hl, hlb, rfl⟩
    obtain ⟨hl', -, he⟩ := hx.choose_spec
    simp only [lev, dif_pos hx]
    generalize hx.choose = v at hl' he
    obtain ⟨l', p'⟩ := v
    obtain rfl : l' = l := by
      by_contra hne
      have := hB l l' (hedge l p l' p' he.symm) hne
      rw [hl, show B l' = true from hl'] at this
      simp at this
    rw [hinj _ he]
  refine ⟨lev, D, hD0, fun x => ?_, fun l hlb p => ?_⟩
  · simp only [lev]
    split_ifs with hx
    · have := hx.choose.2.2
      have hle : ((hx.choose.2 : ℕ) : ℝ) + 1 ≤ N := by
        exact_mod_cast this.trans_le (hN _)
      refine ⟨div_pos (by positivity) hD0, ?_⟩
      rw [div_lt_iff₀ hD0, hD]
      linarith
    · norm_num
  · by_cases hl : B l = true
    · rw [hpos l hl hlb p, div_mul_cancel₀ _ hD0.ne', if_pos hl]
    obtain ⟨d, hd⟩ := exists_nextCorner hlb
    have hT := hsum (nextSide d) l hd.1
    have hd' : ¬Γ.IsBoundarySide (nextSide d) := (not_isBoundarySide_of_nextCorner hd).1
    have hBd : B (nextSide d) = true := by
      rw [hB l (nextSide d) hd.1 hd.2]; simpa using hl
    have hp := p.2
    rw [hglue l d hd p ⟨sideCount c l - 1 - p, by omega⟩
      (by simp only; omega), hpos _ hBd hd', div_mul_cancel₀ _ hD0.ne', if_neg hl]
    simp only
    rw [Nat.sub_sub, Nat.cast_sub (show 1 + (p : ℕ) ≤ sideCount c l by omega)]
    push_cast
    ring

/-- **Levels for the crossings with the interior edges**: distinct on each edge, and with their
order kept by the arcs between the interior sides of a face with a boundary side. -/
theorem IsNormal.exists_levels (h : G.IsNormal Tp α β) (htri : ∀ k, (G.piece k).IsIdealTriangle)
    (hG : G.IsCompatible T Tp π) (hear : T.gluing.HasNoEar) {c : Fin T.numFaces × Fin 3 → ℕ}
    (hc : T.IsNormalWithColour α c) :
    ∃ (X : Set S.punctured) (lev : S.punctured → ℝ), X.Finite ∧
      (∀ x ∈ X, lev x ∈ Ioo (0 : ℝ) (1 / 2)) ∧
      (∀ e, ¬T.gluing.IsBoundaryEdge e → ∀ x ∈ Prod.fst '' α.image,
        (x : S.carrier) ∈ (T.edge e).inner → x ∈ X) ∧
      (∀ e, ¬T.gluing.IsBoundaryEdge e →
        InjOn lev {x ∈ X | (x : S.carrier) ∈ (T.edge e).inner}) ∧
      ∀ (α' : Tangle S.punctured) (β' : ∀ k, Tangle (G.piece k).punctured),
        G.IsNormal Tp α' β' → Prod.fst '' α'.image = Prod.fst '' α.image →
        ∀ k, (∃ e, T.gluing.IsBoundaryEdge (π k e)) → ∀ p q : (β' k).End,
          (Tp k).endEdge (β' k) p = (Tp k).endEdge (β' k) q →
          (∀ b, ¬T.gluing.IsBoundaryEdge (π k ((Tp k).endEdge (β' k) (p.1, b)))) →
          (∀ b, ¬T.gluing.IsBoundaryEdge (π k ((Tp k).endEdge (β' k) (q.1, b)))) →
          lev (G.proj k ((β' k).endPoint p).proj.1) < lev (G.proj k ((β' k).endPoint q).proj.1) →
          lev (G.proj k ((β' k).endPoint (p.1, !p.2)).proj.1) <
            lev (G.proj k ((β' k).endPoint (q.1, !q.2)).proj.1) := by
  classical
  obtain ⟨K, E, place, hπ, -, hglue, hcorner, -⟩ := h.exists_sidePlaces htri hG hc
  obtain ⟨B, hB, hBmid⟩ := exists_sideColouring hear
  have hb : ∀ k e, ((Tp k).edge e).IsBoundary := edge_isBoundary htri
  let pt : ∀ l, Fin (sideCount c l) → S.punctured := fun l p =>
    G.proj (K l.1) ((β (K l.1)).endPoint (place l p).1).proj.1
  have hon : ∀ l p, (pt l p : S.carrier) ∈ (T.edge (T.side l.1 l.2)).inner := fun l p => by
    rw [← hπ l.1 l.2]
    exact (hG.1 _ _).subset ⟨_, (Tp _).endEdge_eq_iff.1 (place l p).2, rfl⟩
  have hinj : ∀ l, Function.Injective (pt l) := fun l p q e => (place l).injective
    (Subtype.ext (h.eq_of_proj_eq hb hG ((place l p).2.trans (place l q).2.symm) e))
  have hsum : ∀ l l', T.gluing.side l.1 l.2 = T.gluing.side l'.1 l'.2 →
      sideCount c l = sideCount c l' := fun l l' e => by
    have h₁ := hc.crossingCount_side l
    rw [e, hc.crossingCount_side l'] at h₁
    simp only [sideTotal] at h₁
    simp only [sideCount]
    omega
  have hedge : ∀ l p l' p', pt l p = pt l' p' → T.side l'.1 l'.2 = T.side l.1 l.2 :=
    fun l p l' p' e => by_contra fun hne =>
      disjoint_left.1 (T.edge_disjoint hne) (e ▸ hon l' p') (hon l p)
  -- the crossings with each edge are the places on each of its sides
  have hcov : ∀ l, ∀ x ∈ Prod.fst '' α.image, (x : S.carrier) ∈ (T.edge (T.side l.1 l.2)).inner →
      ∃ p, pt l p = x := by
    rintro l _ ⟨z, hz, rfl⟩ hxe
    have e := h.ncard_crossings_inter hb hG {(z.1 : S.carrier)} (K l.1) (E l.1 l.2)
    rw [hπ] at e
    have hone : ((fun z : S.punctured × ℝ => (z.1 : S.carrier)) '' α.image ∩
        (T.edge (T.side l.1 l.2)).inner ∩ {(z.1 : S.carrier)}).ncard = 1 :=
      ncard_eq_one.2 ⟨_, Subset.antisymm (fun w hw => hw.2)
        (singleton_subset_iff.2 ⟨⟨⟨z, hz, rfl⟩, hxe⟩, rfl⟩)⟩
    rw [hone] at e
    obtain ⟨a, ha⟩ := Finset.card_pos.1 (e ▸ one_pos)
    obtain ⟨-, hae, hax⟩ := Finset.mem_filter.1 ha
    exact ⟨(place l).symm ⟨a, hae⟩, Subtype.ext (by simpa [pt] using hax)⟩
  obtain ⟨lev, D, hD, hlev, hval⟩ := exists_placeLevel T.gluing pt hB hsum
    (fun k d hd p q e => congrArg Prod.fst (hglue k (nextSide d) hd.2.symm hd.1.symm p q e))
    hedge hinj
  refine ⟨⋃ l ∈ {l | ¬T.gluing.IsBoundarySide l}, range (pt l), lev,
    (toFinite _).biUnion fun l _ => finite_range _, fun x _ => hlev x, fun e he x hx hxe => ?_,
    fun e he => ?_, ?_⟩
  · obtain ⟨l, rfl⟩ := T.gluing.exists_side_eq e
    obtain ⟨p, hp⟩ := hcov l x hx hxe
    exact mem_biUnion he ⟨p, hp⟩
  · -- on each edge the levels differ
    obtain ⟨l, rfl⟩ := T.gluing.exists_side_eq e
    have hpts : ∀ x ∈ {x ∈ ⋃ l ∈ {l | ¬T.gluing.IsBoundarySide l}, range (pt l) |
        (x : S.carrier) ∈ (T.edge (T.gluing.side l.1 l.2)).inner}, ∃ p, pt l p = x := by
      rintro x ⟨hx, hxe⟩
      obtain ⟨l', -, p', rfl⟩ := mem_iUnion₂.1 hx
      exact hcov l _ ⟨_, ⟨_, (h.isPreimage _).subset ((β _).endPoint_mem_support _), rfl⟩, rfl⟩ hxe
    intro x hx y hy hxy
    obtain ⟨p, rfl⟩ := hpts x hx
    obtain ⟨q, rfl⟩ := hpts y hy
    have := congrArg (· * D) hxy
    simp only [hval l he] at this
    obtain rfl : p = q := Fin.ext (by
      split_ifs at this <;> exact_mod_cast (by linarith : ((p : ℕ) : ℝ) = (q : ℕ)))
    rfl
  -- in a face with a boundary side
  intro α' β' h' hsh k hk p q hpq hp hq hlt
  obtain ⟨e, he⟩ := hk
  obtain ⟨f, rfl⟩ := K.surjective k
  obtain ⟨m, rfl⟩ := (E f).surjective e
  rw [hπ] at he
  set k₀ : Fin T.numFaces × Fin 3 := nextSide (f, m) with hk₀
  have hm : T.gluing.IsBoundarySide (prevSide k₀) := by rw [prevSide_nextSide]; exact he
  have hn₀ : ¬T.gluing.IsBoundarySide k₀ := hear _ he
  have hn₁ : ¬T.gluing.IsBoundarySide (nextSide k₀) := fun hb' => hear _ hb' <| by
    rw [nextSide_nextSide, prevSide_nextSide]; exact he
  -- the levels at the two ends of an arc between the interior sides differ by a constant
  let δ : ℝ := if B k₀ then 0 else (sideCount c (nextSide k₀) : ℝ) - sideCount c k₀
  have hpair : ∀ a : (β' (K f)).End,
      (∀ b, ¬T.gluing.IsBoundaryEdge (π (K f) ((Tp (K f)).endEdge (β' (K f)) (a.1, b)))) →
      lev (G.proj (K f) ((β' (K f)).endPoint (a.1, !a.2)).proj.1) * D -
          lev (G.proj (K f) ((β' (K f)).endPoint a).proj.1) * D =
        if (Tp (K f)).endEdge (β' (K f)) a = E f k₀.2 then δ else -δ := by
    intro a ha
    obtain ⟨v, hv, hv'⟩ := h.exists_arc_ends hsh h'.isEmbeddedDiagram h'.isPreimage (K f) a
    have hedge' : ∀ {u w}, ((β (K f)).endPoint u).proj.1 = ((β' (K f)).endPoint w).proj.1 →
        (Tp (K f)).endEdge (β (K f)) u = (Tp (K f)).endEdge (β' (K f)) w := fun {u w} e =>
      ((Tp (K f)).endEdge_eq_iff.2 <| by
        show (((β (K f)).endPoint u).proj.1 : (G.piece (K f)).carrier) ∈ _
        rw [e]
        exact (Tp (K f)).endOnEdge_endEdge (β' (K f)) w)
    rw [← hv, ← hv', ← hedge' hv]
    have hside : ∀ b, ¬T.gluing.IsBoundaryEdge
        (π (K f) ((Tp (K f)).endEdge (β (K f)) (v.1, b))) := fun b => by
      rcases Bool.eq_or_eq_not b v.2 with rfl | rfl
      · rw [show ((v.1, v.2) : (β (K f)).End) = v from rfl, hedge' hv]
        simpa using ha a.2
      · rw [hedge' hv']
        exact ha _
    have hcases : ∀ n m : Fin 3, n = m ∨ n = m + 1 ∨ n = m + 1 + 1 := by decide
    have h3 : ∀ n : Fin 3, n + 1 + 1 ≠ n + 1 ∧ n + 1 + 1 + 1 = n := by decide
    obtain ⟨n, hn⟩ := (E f).surjective ((Tp (K f)).endEdge (β (K f)) v)
    -- corner k₀: the first places of k₀ go to the last ones of the next side
    have hmid : ∀ {i : Fin (sideCount c k₀)} {j : Fin (sideCount c (nextSide k₀))},
        (i : ℕ) < c k₀ → (i : ℕ) + j + 1 = sideCount c (nextSide k₀) →
        lev (pt (nextSide k₀) j) * D - lev (pt k₀ i) * D = δ := fun {i j} hi hij => by
      have hij' : ((i : ℕ) : ℝ) + (j : ℕ) + 1 = sideCount c (nextSide k₀) := by exact_mod_cast hij
      rw [hval _ hn₁, hval _ hn₀, hBmid _ hm]
      simp only [δ]
      cases B k₀ <;> simp <;> linarith
    rcases hcases n m with rfl | rfl | rfl
    · exact absurd (show T.gluing.IsBoundaryEdge _ by
        rw [← hn, hπ]; exact he) (hside v.2)
    · -- the end is on the side k₀
      obtain ⟨i, hi⟩ := (place k₀).surjective ⟨v, hn.symm⟩
      have hv₀ : v = (place k₀ i).1 := (congrArg Subtype.val hi).symm
      have hlt' : (i : ℕ) < c k₀ := by
        by_contra hge
        have hT : sideCount c k₀ = c k₀ + c (f, m) := sideCount_nextSide (f, m)
        have hi' := i.2
        set u := place (f, m) ⟨sideCount c k₀ - 1 - i, by
          have : sideCount c (f, m) = c (f, m) + c (prevSide (f, m)) := rfl
          omega⟩ with hu
        have e := hcorner (f, m) ⟨sideCount c k₀ - 1 - i, by
          have : sideCount c (f, m) = c (f, m) + c (prevSide (f, m)) := rfl
          omega⟩ i (by simp only; omega) (by show _ - 1 - _ + (i : ℕ) + 1 = sideCount c k₀; omega)
        have hv₁ : v = (u.1.1, !u.1.2) := hv₀.trans e
        -- the other end would be on the boundary
        have hrb := hside u.1.2
        rw [show ((v.1, u.1.2) : (β (K f)).End) = u.1 by rw [hv₁], u.2, hπ] at hrb
        exact hrb he
      set j : Fin (sideCount c (nextSide k₀)) := ⟨sideCount c (nextSide k₀) - 1 - i, by
        have := sideCount_nextSide (c := c) k₀; omega⟩
      have hij : (i : ℕ) + j + 1 = sideCount c (nextSide k₀) := by
        have := sideCount_nextSide (c := c) k₀
        show (i : ℕ) + (_ - 1 - i) + 1 = _
        omega
      rw [if_pos (show _ = E f k₀.2 from hn.symm), hv₀]
      exact (congrArg (fun w : (β (K f)).End =>
        lev (G.proj (K f) ((β (K f)).endPoint w).proj.1) * D - lev (pt k₀ i) * D)
        (hcorner k₀ i j hlt' hij).symm).trans (hmid hlt' hij)
    · -- the end is on the side after k₀
      obtain ⟨j, hj⟩ := (place (nextSide k₀)).surjective ⟨v, hn.symm⟩
      have hv₀ : v = (place (nextSide k₀) j).1 := (congrArg Subtype.val hj).symm
      have hge : c (nextSide k₀) ≤ j := by
        by_contra hlt'
        have hT := sideCount_nextSide (c := c) (nextSide k₀)
        have hj' := j.2
        have hj₂ : sideCount c (nextSide (nextSide k₀)) - 1 - j <
            sideCount c (nextSide (nextSide k₀)) := by omega
        have e := hcorner (nextSide k₀) j ⟨_, hj₂⟩ (by omega) (by simp only; omega)
        set u := place (nextSide (nextSide k₀)) ⟨_, hj₂⟩ with hu
        have hrb := hside u.1.2
        have hu₂ : (Tp (K f)).endEdge (β (K f)) (u.1 : (β (K f)).End) =
            E f (nextSide (nextSide k₀)).2 := u.2
        rw [show ((v.1, u.1.2) : (β (K f)).End) = u.1 by rw [hv₀, e]; rfl, hu₂, hπ] at hrb
        exact hrb (show T.gluing.IsBoundarySide (nextSide (nextSide k₀)) by
          rw [nextSide_nextSide]; exact hm)
      set i : Fin (sideCount c k₀) := ⟨sideCount c (nextSide k₀) - 1 - j, by
        have := sideCount_nextSide (c := c) k₀
        have : sideCount c k₀ = c k₀ + c (prevSide k₀) := rfl
        omega⟩
      have hi : (i : ℕ) < c k₀ := by
        have := sideCount_nextSide (c := c) k₀
        have := j.2
        show _ - 1 - _ < _
        omega
      have hij : (i : ℕ) + j + 1 = sideCount c (nextSide k₀) := by
        have := j.2
        show _ - 1 - _ + (j : ℕ) + 1 = _
        omega
      have e := hcorner k₀ i j hi hij
      have hne : ¬(Tp (K f)).endEdge (β (K f)) v = E f k₀.2 := fun e' =>
        (h3 m).1 ((E f).injective (hn.trans e'))
      have hflip : (((place (nextSide k₀) j).1.1, !(place (nextSide k₀) j).1.2) : (β (K f)).End) =
          (place k₀ i).1 := by
        rw [e]
        exact Prod.ext rfl (Bool.not_not _)
      rw [if_neg hne, hv₀, ← hmid hi hij, neg_sub]
      exact congrArg (fun w : (β (K f)).End =>
        lev (G.proj (K f) ((β (K f)).endPoint w).proj.1) * D - lev (pt (nextSide k₀) j) * D) hflip
  have hp' := hpair p hp
  have hq' := hpair q hq
  rw [← hpq] at hq'
  nlinarith [hlt, hD]

end Canon.SurfaceGluing

end
