import Canon.Other.Proofs.Lemmas.Skein.MarkedTrace.CornerForm
import Canon.Other.Proofs.Lemmas.Skein.NormalColouring.RaisedSigning
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.PlaceSigns

/-!
# State sums of normal diagrams with raised arcs

A normal diagram with all signs `+` is cut into the arcs of the faces. Some arcs are raised, among
them those of the faces on the boundary, and some of these are upper, an upper end facing an upper
one across each edge. The state sum is over the states without a bad raised arc, none of which has
a zero factor when its other arcs are positive. Then the coordinates at the first corners are
non-negative, they do not all vanish if there is a strand parallel to the boundary, and when they
do the exponents are at most the signed exponent of the colouring, which occurs.

## Main results

* `Canon.SurfaceGluing.IsNormal.repr_of_raisedStateSum`
-/

noncomputable section

open scoped TensorProduct Manifold

namespace Canon

namespace SurfaceGluing

open Skein BasedQuantumTorus TriangleGluing

variable {S : MarkedSurface} {G : SurfaceGluing S} {T : IdealTriangulation S}
  {Tp : ∀ k, IdealTriangulation (G.piece k)} {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges}
  {α : StatedTangle S.punctured} {β : ∀ k, Tangle (G.piece k).punctured}
  {c H : Fin T.numFaces × Fin 3 → ℕ} {Φ : Fin T.numFaces ≃ Fin G.numPieces}
  {E : ∀ f, Fin 3 ≃ Fin (Tp (Φ f)).numEdges}
  (place : ∀ l : Fin T.numFaces × Fin 3, Fin (sideCount c l) ≃
    {p : (β (Φ l.1)).End // (Tp (Φ l.1)).endEdge (β (Φ l.1)) p = E l.1 l.2})

/-- The point of an end. -/
private def endSite (a : Σ k, (β k).End) : S.punctured × ℝ :=
  G.thickProj a.1 ((β a.1).endPoint a.2).proj

/-- Places over one point are equal or glued. -/
private lemma eq_or_glued_of_endSite_eq (htri : ∀ k, (G.piece k).IsIdealTriangle)
    (hG : G.IsCompatible T Tp π) (hc : T.gluing.IsCornerData fun k => (c k : ℤ))
    (hπ : ∀ f m, π (Φ f) (E f m) = T.side f m)
    (hglue : ∀ k d, T.gluing.NextCorner k d →
      ∀ (p : Fin (sideCount c k)) (q : Fin (sideCount c (nextSide d))),
        (p : ℕ) + q + 1 = sideCount c k →
        endSite (β := β) ⟨Φ k.1, (place k p).1⟩ = endSite ⟨Φ d.1, (place (nextSide d) q).1⟩)
    {l l' : Fin T.numFaces × Fin 3} (i : Fin (sideCount c l)) (i' : Fin (sideCount c l'))
    (e : endSite (β := β) ⟨Φ l.1, (place l i).1⟩ = endSite ⟨Φ l'.1, (place l' i').1⟩) :
    (l = l' ∧ (i : ℕ) = i') ∨ ∃ d, T.gluing.NextCorner l d ∧ l' = nextSide d ∧
      (i : ℕ) + i' + 1 = sideCount c l := by
  have hinner : ∀ l i, (G.proj (Φ l.1) ((β (Φ l.1)).endPoint (place l i).1).proj.1 : S.carrier) ∈
      (T.edge (T.side l.1 l.2)).inner := fun l i => by
    rw [← hπ]
    exact (hG.1 _ _).subset ⟨_, (Tp _).endEdge_eq_iff.1 (place l i).2, rfl⟩
  have hsame : ∀ l i i', endSite (β := β) ⟨Φ l.1, (place l i).1⟩ =
      endSite ⟨Φ l.1, (place l i').1⟩ → i = i' := fun l i i' e => by
    refine (place l).injective (Subtype.ext ((β (Φ l.1)).endPoint_injective (Prod.ext ?_ ?_)))
    · exact injOn_proj_edge (fun k e => edge_isBoundary htri k e) hG (E l.1 l.2)
        ((Tp _).endEdge_eq_iff.1 (place l i).2) ((Tp _).endEdge_eq_iff.1 (place l i').2)
        (congrArg Subtype.val (congrArg Prod.fst e :))
    · exact (congrArg Prod.snd e :)
  by_cases hl : l = l'
  · subst hl
    exact .inl ⟨rfl, congrArg Fin.val (hsame l i i' e)⟩
  obtain ⟨d, rfl⟩ : ∃ d, l' = nextSide d := ⟨prevSide l', (nextSide_prevSide l').symm⟩
  have he : T.gluing.side (nextSide d).1 (nextSide d).2 = T.gluing.side l.1 l.2 := by
    by_contra hne
    have e' : (G.proj _ _ : S.carrier) = _ := congrArg Subtype.val (congrArg Prod.fst e :)
    exact Set.disjoint_left.1 (T.edge_disjoint hne) (hinner _ i') (e' ▸ hinner _ i)
  have hd : T.gluing.NextCorner l d := ⟨he, Ne.symm hl⟩
  have hT : sideCount c (nextSide d) = sideCount c l := by
    have := IsHug.sideTotal_eq hc hd
    simp only [sideTotal, sideCount] at this ⊢
    omega
  have hi := i.isLt
  have hq : sideCount c l - 1 - i < sideCount c (nextSide d) := by omega
  have e'' := congrArg Fin.val
    (hsame (nextSide d) _ _ ((hglue l d hd i ⟨_, hq⟩ (by simp only; omega)).symm.trans e))
  simp only at e''
  exact .inr ⟨d, hd, rfl, by omega⟩

/-- The turning strands, negative, give a compatible state without bad arcs. -/
private lemma exists_hugState (hG : G.IsCompatible T Tp π) (hα : α.IsPlus)
    (b : ∀ k, Fin (β k).numArcs → Bool)
    (hc : T.gluing.IsCornerData fun k => (c k : ℤ)) (hear : T.gluing.HasNoEar)
    (hH : T.gluing.IsHug c H) (hπ : ∀ f m, π (Φ f) (E f m) = T.side f m)
    (hpartner : ∀ {l l' : Fin T.numFaces × Fin 3} (i : Fin (sideCount c l))
      (i' : Fin (sideCount c l')),
      endSite (β := β) ⟨Φ l.1, (place l i).1⟩ = endSite ⟨Φ l'.1, (place l' i').1⟩ →
      (l = l' ∧ (i : ℕ) = i') ∨ ∃ d, T.gluing.NextCorner l d ∧ l' = nextSide d ∧
        (i : ℕ) + i' + 1 = sideCount c l)
    (hpair : ∀ {l : Fin T.numFaces × Fin 3} (p : Fin (sideCount c l))
      (q : Fin (sideCount c (nextSide l))), (p : ℕ) < c l →
      (p : ℕ) + q + 1 = sideCount c (nextSide l) →
      (place l p).1 = ((place l p).1.1, !b (Φ l.1) (place l p).1.1) ∧
        (place (nextSide l) q).1 = ((place l p).1.1, b (Φ l.1) (place l p).1.1)) :
    ∃ s : ∀ k, (β k).End → ℤˣ, G.IsCompatibleState α β s ∧
      (∀ k i, ¬(s k (i, b k i) = -1 ∧ s k (i, !b k i) = 1)) ∧
      ∀ l (i : Fin (sideCount c l)),
        s (Φ l.1) (place l i).1 = -1 ↔ T.gluing.hugSigning c H l i := by
  classical
  let N : Set (Σ k, (β k).End) :=
    {a | ∃ l, ∃ i : Fin (sideCount c l), T.gluing.hugSigning c H l i ∧ ⟨Φ l.1, (place l i).1⟩ = a}
  let s : ∀ k, (β k).End → ℤˣ := fun k p => if ⟨k, p⟩ ∈ N then -1 else 1
  have hs : ∀ l (i : Fin (sideCount c l)),
      s (Φ l.1) (place l i).1 = -1 ↔ T.gluing.hugSigning c H l i := fun l i => by
    refine ⟨fun e => ?_, fun e => if_pos ⟨l, i, e, rfl⟩⟩
    by_cases hN : (⟨Φ l.1, (place l i).1⟩ : Σ k, (β k).End) ∈ N
    · obtain ⟨l', i', e', ee⟩ := hN
      obtain ⟨rfl, hii⟩ := place_inj place ee
      rwa [← hii]
    · rw [show s (Φ l.1) (place l i).1 = 1 from if_neg hN] at e
      exact absurd e (by decide)
  have hflat := hH.isFlatSigning_hugSigning hear hc
  refine ⟨s, ⟨fun k p k' p' e => ?_, fun k p q e => ?_⟩, fun k i => ?_, hs⟩
  · obtain ⟨l, j, hj⟩ := exists_place place k p
    obtain ⟨l', j', hj'⟩ := exists_place place k' p'
    obtain ⟨rfl, hp⟩ := Sigma.mk.inj hj
    obtain rfl := eq_of_heq hp
    obtain ⟨rfl, hp⟩ := Sigma.mk.inj hj'
    obtain rfl := eq_of_heq hp
    have hiff : T.gluing.hugSigning c H l j ↔ T.gluing.hugSigning c H l' j' := by
      rcases hpartner j j' e with ⟨rfl, e'⟩ | ⟨d, hd, rfl, e'⟩
      · rw [e']
      · rw [hflat.glue l d hd j j.isLt, show sideCount c l - 1 - j = j' by omega]
    have key : ∀ u v : ℤˣ, (u = -1 ↔ v = -1) → u = v := fun u v => by
      rcases Int.units_eq_one_or u with rfl | rfl <;>
        rcases Int.units_eq_one_or v with rfl | rfl <;> simp
    exact key _ _ ((hs l j).trans (hiff.trans (hs l' j').symm))
  · obtain ⟨l, j, hj⟩ := exists_place place k p
    obtain ⟨rfl, hp⟩ := Sigma.mk.inj hj
    obtain rfl := eq_of_heq hp
    rw [hα q]
    refine (Int.units_eq_one_or _).resolve_right fun u => ((hs l j).1 u).1 ?_
    refine (T.gluing_isBoundaryEdge_iff _).2
      ((T.edge _).isInterior_or_isBoundary.resolve_left fun hint => ?_)
    have hy : (G.proj (Φ l.1) ((β (Φ l.1)).endPoint (place l j).1).proj.1 : S.carrier) ∈
        (T.edge (T.gluing.side l.1 l.2)).inner := by
      rw [show T.gluing.side l.1 l.2 = π (Φ l.1) (E l.1 l.2) from (hπ l.1 l.2).symm]
      exact (hG.1 _ _).subset ⟨_, (Tp _).endEdge_eq_iff.1 (place l j).2, rfl⟩
    rw [show (G.proj (Φ l.1) ((β (Φ l.1)).endPoint (place l j).1).proj.1 : S.carrier) = _ from
      congrArg Subtype.val (congrArg Prod.fst e :)] at hy
    exact (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left (hint hy)
      ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1
        (α.toTangle.isTangleBand.end_boundary q.1 q.2))
  · rintro ⟨hin, hout⟩
    obtain ⟨l, j, hj⟩ := exists_place place k (i, b k i)
    obtain ⟨rfl, hp⟩ := Sigma.mk.inj hj
    replace hp := eq_of_heq hp
    rw [hp] at hin
    have hh := (hs l j).1 hin
    have hlt := j.isLt
    rcases lt_or_ge (j : ℕ) (c l) with hjc | hjc
    · have hq : sideCount c (nextSide l) - 1 - j < sideCount c (nextSide l) := by
        rw [sideCount_nextSide]; omega
      have e := (hpair j ⟨_, hq⟩ hjc (by simp only; have := sideCount_nextSide (c := c) l; omega)).1
      rw [← hp] at e
      simp at e
    · obtain ⟨l, rfl⟩ : ∃ l', l = nextSide l' := ⟨prevSide l, (nextSide_prevSide l).symm⟩
      have hT := sideCount_nextSide (c := c) l
      set m := sideCount c (nextSide l) - 1 - j with hm
      have hmc : m < c l := by omega
      have hpm : m < sideCount c l := by rw [sideCount]; omega
      rw [show (j : ℕ) = sideCount c (nextSide l) - 1 - m by omega] at hh
      have ho := (hs l ⟨m, hpm⟩).2 (hflat.out_of_in l m hmc hh)
      obtain ⟨e₁, e₂⟩ := hpair ⟨m, hpm⟩ j hmc (by simp only; omega)
      rw [← hp] at e₂
      obtain ⟨e₃, -⟩ := Prod.mk.inj e₂
      rw [e₁, ← e₃] at ho
      exact absurd (ho.symm.trans hout) (by decide)

variable {K : Type*} [Field K] {ω : Kˣ}

/-- **The trace of a normal diagram with raised arcs**: its coordinates at the first corners are
non-negative, not all zero with a strand parallel to the boundary, and on flat exponents the top
is the signed exponent. -/
theorem IsNormal.repr_of_raisedStateSum (h : G.IsNormal Tp α.toTangle β)
    (htri : ∀ k, (G.piece k).IsIdealTriangle) (hG : G.IsCompatible T Tp π)
    (hear : T.gluing.HasNoEar) (hα : α.IsPlus) {c : Fin T.numFaces × Fin 3 → ℕ}
    (hc : T.IsNormalWithColour α.toTangle c)
    (upper raised : ∀ k, Fin (β k).numArcs → Bool) (b : ∀ k, Fin (β k).numArcs → Bool)
    (hb : ∀ k i, ∃ f n, (Tp k).side f (n + 1) = (Tp k).endEdge (β k) (i, b k i) ∧
      (Tp k).side f n = (Tp k).endEdge (β k) (i, !b k i))
    (hur : ∀ k i, upper k i = true → raised k i = true)
    (hglue : ∀ k p k' p', G.thickProj k ((β k).endPoint p).proj =
      G.thickProj k' ((β k').endPoint p').proj → upper k p.1 = upper k' p'.1)
    (hbd : ∀ k p, T.gluing.IsBoundaryEdge (π k ((Tp k).endEdge (β k) p)) → upper k p.1 = true)
    (hbdface : ∀ k e, T.gluing.IsBoundaryEdge (π k e) → ∀ i, raised k i = true)
    {x : T.gluing.ChekhovFockAlgebra ω}
    (v : ∀ k, ((β k).End → ℤˣ) → K)
    (hsum : gluingMapPi ω T.gluing.skewAdjacency ω (fun k => (Tp k).gluing.skewAdjacency) π x =
      ∑ s ∈ G.compatibleStates α β, PiTensorProduct.tprod K fun k =>
        v k (s k) • monomial ω (Tp k).gluing.skewAdjacency
          (signSum ((Tp k).endEdge (β k)) (s k)))
    (hzero : ∀ k s, v k s ≠ 0 → ∀ i, raised k i = true →
      ¬(s (i, b k i) = -1 ∧ s (i, !b k i) = 1))
    (hunit : ∀ k s, (∀ i, raised k i = true → ¬(s (i, b k i) = -1 ∧ s (i, !b k i) = 1)) →
      (∀ p, raised k p.1 = false → s p = 1) → v k s ≠ 0) :
    (∀ y, (basis ω T.gluing.skewAdjacency).repr x y ≠ 0 →
        ∀ k, T.gluing.IsBoundarySide (nextSide k) → 0 ≤ T.gluing.cornerForm k y) ∧
    (T.gluing.HasBoundaryChain c → ∀ y, (basis ω T.gluing.skewAdjacency).repr x y ≠ 0 →
        ∃ k, T.gluing.IsBoundarySide (nextSide k) ∧ T.gluing.cornerForm k y ≠ 0) ∧
    ∀ H, T.gluing.IsHug c H →
      (basis ω T.gluing.skewAdjacency).repr x (T.gluing.signedExponent c H) ≠ 0 ∧
      ∀ y, (basis ω T.gluing.skewAdjacency).repr x y ≠ 0 →
        (∀ k, T.gluing.IsBoundarySide (nextSide k) → T.gluing.cornerForm k y = 0) →
          y ≤ T.gluing.signedExponent c H := by
  classical
  obtain ⟨Φ, E, place, hπ, hrot, hsides, hcornerP, -⟩ := h.exists_sidePlaces htri hG hc
  have hglueP := fun k d (hd : T.gluing.NextCorner k d) =>
    hsides k (nextSide d) (Ne.symm hd.2) hd.1.symm
  have hcd := hc.isCornerData
  have hpair := @place_nextSide_eq _ _ _ _ _ _ _ _ place b hb hrot hcornerP
  let Good : (∀ k, (β k).End → ℤˣ) → Prop := fun s => G.IsCompatibleState α β s ∧
    ∀ k i, raised k i = true → ¬(s k (i, b k i) = -1 ∧ s k (i, !b k i) = 1)
  let N : (∀ k, (β k).End → ℤˣ) → Fin T.numFaces × Fin 3 → ℕ → Prop := fun s =>
    placesWhere place fun a => s a.1 a.2 = -1
  let U := placesWhere place fun a => upper a.1 a.2.1 = true
  let R := placesWhere place fun a => raised a.1 a.2.1 = true
  have hTd : ∀ {k d}, T.gluing.NextCorner k d → sideCount c (nextSide d) = sideCount c k :=
    fun hd => by
      have := IsHug.sideTotal_eq hcd hd
      simp only [sideTotal, sideCount] at this ⊢
      omega
  have hplaces : ∀ (q : (Σ k, (β k).End) → Prop),
      (∀ a a', endSite (β := β) a = endSite a' → (q a ↔ q a')) → ∀ k d, T.gluing.NextCorner k d →
        ∀ p < sideCount c k, (placesWhere place q k p ↔
          placesWhere place q (nextSide d) (sideCount c k - 1 - p)) := fun q hq k d hd p hp => by
    have hp' : sideCount c k - 1 - p < sideCount c (nextSide d) := by rw [hTd hd]; omega
    have e := hq ⟨Φ k.1, (place k ⟨p, hp⟩).1⟩ ⟨Φ d.1, (place (nextSide d) ⟨_, hp'⟩).1⟩
      (hglueP k d hd ⟨p, hp⟩ ⟨_, hp'⟩ (by simp only; omega))
    exact ⟨fun ⟨_, a⟩ => ⟨hp', e.1 a⟩, fun ⟨_, a⟩ => ⟨hp, e.2 a⟩⟩
  have hbdry : ∀ l i, T.gluing.IsBoundarySide l → T.gluing.IsBoundaryEdge
      (π (Φ l.1) ((Tp (Φ l.1)).endEdge (β (Φ l.1)) (place l i).1)) := fun l i hl => by
    rw [(place l i).2, hπ]
    exact hl
  have hsigning : ∀ s, Good s → T.gluing.IsRaisedSigning c U R (N s) := fun s hs =>
    { glue := hplaces _ fun a a' e => by rw [hs.1.1 a.1 a.2 a'.1 a'.2 e]
      boundary := fun l hl p _ ⟨hp, hn⟩ => by
        obtain ⟨q, hq⟩ := hG.exists_endPoint_over h.isPreimage
          ((Tp _).endOnEdge_endEdge (β (Φ l.1)) (place l ⟨p, hp⟩).1) (hbdry l _ hl)
        have hn := ((hs.1.2 _ _ q hq).trans (hα q)).symm.trans hn
        exact absurd hn (by decide)
      out_of_in := fun l j hj ⟨hp, hr⟩ ⟨hq, hin⟩ => by
        obtain ⟨e₁, e₂⟩ := hpair ⟨j, hp⟩ ⟨_, hq⟩ hj
          (by simp only; have := sideCount_nextSide (c := c) l; omega)
        dsimp only at hin hr
        rw [e₂] at hin
        refine ⟨hp, (Int.units_eq_one_or _).resolve_left fun h1 => hs.2 _ _ hr ⟨hin, ?_⟩⟩
        rw [e₁] at h1
        exact h1
      upper_glue := hplaces _ fun a a' e => by rw [hglue a.1 a.2 a'.1 a'.2 e]
      upper_boundary := fun l hl p hp => ⟨hp, hbd _ _ (hbdry l _ hl)⟩
      upper_iff := fun l j hj => by
        have hp : j < sideCount c l := by rw [sideCount]; omega
        have hq : sideCount c (nextSide l) - 1 - j < sideCount c (nextSide l) := by
          rw [sideCount_nextSide]; omega
        have e := congrArg Prod.fst (hpair ⟨j, hp⟩ ⟨_, hq⟩ hj
          (by simp only; have := sideCount_nextSide (c := c) l; omega)).2
        dsimp only at e
        exact ⟨fun ⟨_, a⟩ => ⟨hp, (congrArg (upper (Φ l.1)) e).symm.trans a⟩,
          fun ⟨_, a⟩ => ⟨hq, (congrArg (upper (Φ l.1)) e).trans a⟩⟩
      raised_of_upper := fun l j _ ⟨hp, a⟩ => ⟨hp, hur _ _ a⟩
      raised_of_boundary := fun k hk l hl j hj =>
        ⟨by rw [sideCount]; omega, hbdface _ (E l.1 (k.2 + 1)) (by rw [hπ, hl]; exact hk) _⟩ }
  -- exponents are those of the negative places
  have hexp : ∀ (s : ∀ k, (β k).End → ℤˣ) l,
      signSum ((Tp (Φ l.1)).endEdge (β (Φ l.1))) (s (Φ l.1)) (E l.1 l.2) =
        signingExponent c (N s) l := fun s l => by
    rw [signSum_eq_sub_two_mul (s (Φ l.1)) (place l), signingExponent, sideTotal,
      show (sideCount c l : ℤ) = c l + c (prevSide l) from Nat.cast_add _ _]
    congr
  have hexy : ∀ (s : ∀ k, (β k).End → ℤˣ) y,
      (∀ k, signSum ((Tp k).endEdge (β k)) (s k) = y ∘ π k) →
        ∀ l, y (T.gluing.side l.1 l.2) = signingExponent c (N s) l := fun s y hy l => by
    rw [← hexp, hy, Function.comp_apply, hπ]
    rfl
  have hform : ∀ (s : ∀ k, (β k).End → ℤˣ) y,
      (∀ k, signSum ((Tp k).endEdge (β k)) (s k) = y ∘ π k) → ∀ k,
        T.gluing.cornerForm k y = signingExponent c (N s) k +
          signingExponent c (N s) (nextSide k) - signingExponent c (N s) (prevSide k) :=
    fun s y hy k => by
      rw [← hexy s y hy k, ← hexy s y hy (nextSide k), ← hexy s y hy (prevSide k)]
      rfl
  have hstate : ∀ y, (basis ω T.gluing.skewAdjacency).repr x y ≠ 0 → ∃ s, Good s ∧
      ∀ k, signSum ((Tp k).endEdge (β k)) (s k) = y ∘ π k := fun y hy => by
    obtain ⟨s, hs, hne, hey⟩ := exists_of_repr_ne_zero_of_sum ω π hG.2.1 (G.compatibleStates α β)
      _ hsum (fun s k => v k (s k)) (fun s k => signSum ((Tp k).endEdge (β k)) (s k))
      (fun _ _ _ => rfl) hy
    exact ⟨s, ⟨(Finset.mem_filter.1 hs).2, fun k => hzero k _ (hne k)⟩, hey⟩
  refine ⟨fun y hy k hk => ?_, fun hchain y hy => ?_, fun H hH => ⟨?_, fun y hy hflaty e => ?_⟩⟩
  · obtain ⟨s, hs, hey⟩ := hstate y hy
    rw [hform s y hey]
    exact (hsigning s hs).first_coordinate_nonneg hk
  · obtain ⟨s, hs, hey⟩ := hstate y hy
    by_contra! hall
    exact ((hsigning s hs).isFlatSigning fun k hk => by
      have := hall k hk
      rw [hform s y hey] at this
      omega).not_hasBoundaryChain hcd hchain
  · -- the state of the turning strands
    obtain ⟨s₀, hs₀c, hs₀b, hs₀⟩ := exists_hugState place hG hα b hcd hear hH hπ
      (fun i i' => eq_or_glued_of_endSite_eq place htri hG hcd hπ hglueP i i') hpair
    have hgood : Good s₀ := ⟨hs₀c, fun k i _ => hs₀b k i⟩
    have hsign : ∀ l, signingExponent c (N s₀) l = T.gluing.signedSide c H l := fun l => by
      rw [← signingExponent_hugSigning c H l]
      simp only [signingExponent]
      congr 4
      refine Finset.filter_congr fun p hp => ?_
      have hp := Finset.mem_range.1 hp
      exact ⟨fun ⟨_, a⟩ => (hs₀ l ⟨p, hp⟩).1 a, fun a => ⟨hp, (hs₀ l ⟨p, hp⟩).2 a⟩⟩
    have hex₀ : ∀ k, signSum ((Tp k).endEdge (β k)) (s₀ k) =
        T.gluing.signedExponent c H ∘ π k := fun k => funext fun e => by
      obtain ⟨f, rfl⟩ := Φ.surjective k
      obtain ⟨n, rfl⟩ := (E f).surjective e
      rw [hexp s₀ (f, n), hsign, Function.comp_apply, hπ]
      exact (hH.signedExponent_side hcd (f, n)).symm
    rw [repr_eq_sum_ite_of_sum ω π hG.2.1 (G.compatibleStates α β) _ hsum (fun s k => v k (s k))
        (fun s k => signSum ((Tp k).endEdge (β k)) (s k)) (fun _ _ _ => rfl),
      Finset.sum_eq_single_of_mem s₀ (show s₀ ∈ G.compatibleStates α β from
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hs₀c⟩)
        (fun s hs hne => ?_), if_pos hex₀]
    · refine Finset.prod_ne_zero_iff.2 fun k _ => hunit k _ (hgood.2 k) fun p hp => ?_
      obtain ⟨l, j, hj⟩ := exists_place place k p
      obtain ⟨rfl, hp'⟩ := Sigma.mk.inj hj
      obtain rfl := eq_of_heq hp'
      refine (Int.units_eq_one_or _).resolve_right fun u => ?_
      obtain ⟨_, hup⟩ :=
        ((hsigning s₀ hgood).iff_hugSigning hear hcd hH hsign j.isLt).2 ⟨j.isLt, u⟩
      exact absurd (hur _ _ hup) (by simp [hp])
    · split_ifs with hey
      swap
      · rfl
      by_contra h0
      have hs' : Good s := ⟨(Finset.mem_filter.1 hs).2, fun k =>
        hzero k _ fun hk => h0 (Finset.prod_eq_zero (Finset.mem_univ k) hk)⟩
      have hsig : ∀ l, signingExponent c (N s) l = T.gluing.signedSide c H l := fun l => by
        rw [← hexy s _ hey, hH.signedExponent_side hcd]
      refine hne (funext fun k => funext fun p => ?_)
      obtain ⟨l, j, hj⟩ := exists_place place k p
      obtain ⟨rfl, hp'⟩ := Sigma.mk.inj hj
      obtain rfl := eq_of_heq hp'
      have hiff := ((hsigning s hs').iff_hugSigning hear hcd hH hsig j.isLt).1
      have key : ∀ u w : ℤˣ, (u = -1 ↔ w = -1) → u = w := fun u w => by
        rcases Int.units_eq_one_or u with rfl | rfl <;>
          rcases Int.units_eq_one_or w with rfl | rfl <;> simp
      exact key _ _ (Iff.trans ⟨fun a => hiff.1 ⟨j.isLt, a⟩, fun a => (hiff.2 a).2⟩ (hs₀ l j).symm)
  · obtain ⟨s, hs, hey⟩ := hstate y hy
    obtain ⟨l, rfl⟩ := T.gluing.exists_side_eq e
    rw [hexy s y hey l, hH.signedExponent_side hcd]
    refine (hsigning s hs).signingExponent_le hear hcd hH (fun k hk => ?_) l
    have := hflaty k hk
    rw [hform s y hey] at this
    omega

end SurfaceGluing

end Canon

end
