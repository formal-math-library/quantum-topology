import Canon.Other.Proofs.Lemmas.Manifold.EdgeOrientation
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.SideOrder
import Canon.Other.Proofs.Lemmas.Skein.NormalColouring.BoundaryStates
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.FaceArcs
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.LiftOrder

/-!
# The places of the ends of a normal diagram on the sides

The ends of a normal diagram on a side of a face are put in the places of the side, counted from
the vertex of its corner. Then the arcs at a corner join its first places to the last ones of the
next side, the two sides on an edge have their places in opposite orders, and in the piece over the
face the places run against the direction of the boundary.

## Main results

* `Canon.SurfaceGluing.IsNormal.exists_sidePlaces`
-/

noncomputable section

open Set Function

namespace Canon

open Skein TriangleGluing

variable {S : MarkedSurface}

/-- An arc with a chosen first end. -/
private lemma IsFaceArc.exists_oriented {u : ℝ → EuclideanPlane} (hu : IsFaceArc u) (b : Bool) :
    ∃ w, IsFaceArc w ∧ w '' Icc 0 1 ⊆ u '' Icc 0 1 ∧ w 0 = u (endTime b) ∧
      w 1 = u (endTime !b) := by
  cases b
  · exact ⟨u, hu, subset_rfl, rfl, rfl⟩
  · refine ⟨_, hu.reverse, ?_, by simp [endTime], by simp [endTime]⟩
    rintro _ ⟨t, ht, rfl⟩
    exact mem_image_of_mem u ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- Disjoint arcs from one side do not interleave. -/
private lemma IsFaceArc.false_of_interleaved {u v : ℝ → EuclideanPlane} (hu : IsFaceArc u)
    (hv : IsFaceArc v) (hd : Disjoint (u '' Icc 0 1) (v '' Icc 0 1)) {b b' : Bool}
    {n i j : Fin 3} {s s' t t' : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hs' : s' ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) (ht' : t' ∈ Ioo (0 : ℝ) 1)
    (e₀ : u (endTime b) = sidePath n s) (e₁ : u (endTime !b) = sidePath (n + i) s')
    (d₀ : v (endTime b') = sidePath n t) (d₁ : v (endTime !b') = sidePath (n + j) t')
    (hi : i ≠ 0) (hst : s < t) (h : (i : ℕ) + s' < (j : ℕ) + t') : False := by
  obtain ⟨w, hw, hwu, w₀, w₁⟩ := hu.exists_oriented b
  obtain ⟨x, hx, hxv, x₀, x₁⟩ := hv.exists_oriented b'
  exact hw.false_of_interleaved_of_ends hx (hd.mono hwu hxv) hs hs' ht ht' (w₀.trans e₀)
    (w₁.trans e₁) (x₀.trans d₀) (x₁.trans d₁) hi hst h

section Rank

variable {P : Type*} [Fintype P] {side : P → Fin 3} {τ : P → ℝ} {opp : P → P}

open Finset in
/-- The rank of an end on its side. -/
private def sideRank (side : P → Fin 3) (τ : P → ℝ) (p : P) : ℕ :=
  #{q | side q = side p ∧ τ q < τ p}

open Finset in
private lemma sideRank_lt_card (p : P) :
    sideRank side τ p < #{q | side q = side p} :=
  card_lt_card ((Finset.ssubset_iff_of_subset fun q => by simp +contextual).2 ⟨p, by simp⟩)

open Finset in
private lemma sideRank_injOn (hinj : ∀ p q, side p = side q → τ p = τ q → p = q) {p q : P}
    (hpq : side p = side q) (h : sideRank side τ p = sideRank side τ q) : p = q := by
  have key : ∀ p q, side p = side q → τ p < τ q → sideRank side τ p < sideRank side τ q :=
    fun p q e l => card_lt_card <| (Finset.ssubset_iff_of_subset fun r => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_imp]
      exact fun a b => ⟨a.trans e, b.trans l⟩).2 ⟨p, by simp [e, l]⟩
  rcases lt_trichotomy (τ p) (τ q) with l | l | l
  exacts [absurd h (key p q hpq l).ne, hinj p q hpq l, absurd h (key q p hpq.symm l).ne']

open Finset in
omit [Fintype P] in
private lemma card_lt_add_card_lt (U : Finset P) (hinj : InjOn τ U) {p : P} (hp : p ∈ U) :
    #{q ∈ U | τ q < τ p} + #{q ∈ U | τ p < τ q} + 1 = U.card := by
  classical
  rw [add_assoc, ← card_filter_add_card_filter_not (s := U) fun q => τ q < τ p,
    Nat.add_right_inj]
  have : ({q ∈ U | ¬τ q < τ p} : Finset P) = insert p {q ∈ U | τ p < τ q} := by
    ext q
    simp only [Finset.mem_insert, Finset.mem_filter, not_lt]
    refine ⟨fun ⟨hq, h⟩ => ?_, ?_⟩
    · rcases h.lt_or_eq with h | h
      exacts [.inr ⟨hq, h⟩, .inl (hinj hq hp h.symm)]
    · rintro (rfl | ⟨hq, h⟩)
      exacts [⟨hp, le_rfl⟩, ⟨hq, h.le⟩]
  rw [this, card_insert_of_notMem (by simp)]

open Finset in
/-- When the ends at the first corner of a side come first and the arcs there reverse the order,
the first places of a side are joined to the last ones of the next. -/
private lemma side_opp_and_sideRank_opp (hopp : Involutive opp)
    (hne : ∀ p, side (opp p) ≠ side p) (hinj : ∀ p q, side p = side q → τ p = τ q → p = q)
    (hfirst : ∀ p q, side q = side p → side (opp p) = side p + 1 → side (opp q) = side p + 2 →
      τ p < τ q)
    (hanti : ∀ p q, side q = side p → side (opp p) = side p + 1 → side (opp q) = side p + 1 →
      τ p < τ q → τ (opp q) < τ (opp p))
    (c : Fin 3 → ℕ) (hcard : ∀ n, #{p | side p = n} = c n + c (n + 2)) {p : P}
    (hp : sideRank side τ p < c (side p)) :
    side (opp p) = side p + 1 ∧
      sideRank side τ p + sideRank side τ (opp p) + 1 = c (side p + 1) + c (side p) := by
  classical
  let A : Fin 3 → Finset P := fun n => {q | side q = n ∧ side (opp q) = n + 1}
  have hmemA : ∀ {n q}, q ∈ A n ↔ side q = n ∧ side (opp q) = n + 1 := by simp [A]
  have hfin : ∀ n m : Fin 3, m ≠ n → m = n + 1 ∨ m = n + 2 := by decide
  have hshift : ∀ n : Fin 3, n + 1 + 2 = n ∧ n + 2 + 1 = n ∧ n + 1 + 1 = n + 2 ∧
      n + 2 + 2 = n + 1 ∧ n ≠ n + 2 ∧ n + 1 ≠ n + 2 := by decide
  have hU : ∀ n, ({q | side q = n + 1} : Finset P) = A (n + 1) ∪ (A n).image opp := fun n => by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hmemA,
        Finset.mem_image]
    constructor
    · intro hq
      rcases hfin _ _ (hne q) with h | h <;> rw [hq] at h
      · exact .inl ⟨hq, h⟩
      · refine .inr ⟨opp q, ⟨?_, by rw [hopp q, hq]⟩, hopp q⟩
        rw [h, (hshift n).1]
    · rintro (⟨h, -⟩ | ⟨r, ⟨-, h⟩, rfl⟩) <;> exact h
  have hdisj : ∀ n, Disjoint (A (n + 1)) ((A n).image opp) := fun n => by
    rw [Finset.disjoint_left]
    intro q hq hq'
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hq'
    rw [hmemA, hopp r] at hq
    rw [hmemA] at hr
    rw [hq.2, (hshift n).2.2.1] at hr
    exact (hshift n).2.2.2.2.1 hr.1.symm
  have hA : ∀ n, #(A n) = c n := by
    have e : ∀ n, #(A (n + 1)) + #(A n) = c (n + 1) + c n := fun n => by
      rw [← Finset.card_image_of_injective (A n) hopp.injective, ← card_union_of_disjoint (hdisj n),
        ← hU, hcard, (hshift n).1]
    intro n
    have e₀ := e n
    have e₁ := e (n + 1)
    have e₂ := e (n + 2)
    rw [(hshift n).2.2.1] at e₁
    rw [(hshift n).2.1] at e₂
    omega
  set n := side p with hn
  have hpA : side (opp p) = n + 1 := (hfin _ _ (hne p)).resolve_right fun hB => by
    refine not_le_of_gt hp (((hA n).symm.le).trans (card_le_card fun q hq => ?_))
    rw [hmemA] at hq
    simpa [hq.1, ← hn] using hfirst q p (hq.1.symm) (by rw [hq.2, hq.1]) (by rw [hB, hq.1])
  refine ⟨hpA, ?_⟩
  have hp' : p ∈ A n := hmemA.2 ⟨hn.symm, hpA⟩
  have h₁ : ({q | side q = side p ∧ τ q < τ p} : Finset P) = {q ∈ A n | τ q < τ p} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_filter, hmemA, ← hn]
    refine ⟨fun ⟨hq, h⟩ => ⟨⟨hq, ?_⟩, h⟩, fun ⟨⟨hq, _⟩, h⟩ => ⟨hq, h⟩⟩
    refine (hfin _ _ (hne q)).elim (by rw [hq]; exact id) fun hB => ?_
    exact absurd (hfirst p q hq hpA (by rw [hB, hq])) h.not_gt
  have h₂ : ({q | side q = side (opp p) ∧ τ q < τ (opp p)} : Finset P) =
      A (n + 1) ∪ ({q ∈ A n | τ p < τ q}).image opp := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image,
        Finset.mem_filter, hpA]
    constructor
    · rintro ⟨hq, h⟩
      rcases (hU n).subset (Finset.mem_filter.2 <| And.intro (Finset.mem_univ _) hq) |>
          Finset.mem_union.1 with h' | h'
      · exact .inl h'
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 h'
      refine .inr ⟨r, ⟨hr, lt_of_not_ge fun hle => ?_⟩, rfl⟩
      obtain ⟨hr₀, hr₁⟩ := hmemA.1 hr
      rcases hle.lt_or_eq with hlt | heq
      · exact h.not_gt (hanti r p hr₀.symm (by rw [hr₁, hr₀]) (by rw [hpA, hr₀]) hlt)
      · exact h.ne (by rw [hinj r p hr₀ heq])
    · rintro (h | ⟨r, ⟨hr, hlt⟩, rfl⟩)
      · obtain ⟨hq₀, hq₁⟩ := hmemA.1 h
        refine ⟨hq₀, hfirst q (opp p) (by rw [hpA, hq₀]) (by rw [hq₁, hq₀]) ?_⟩
        rw [hopp p, hq₀, (hshift n).1]
      · obtain ⟨hr₀, hr₁⟩ := hmemA.1 hr
        exact ⟨hr₁, hanti p r hr₀ hpA hr₁ hlt⟩
  have e := card_lt_add_card_lt (A n) (fun q hq r hr e => hinj q r (by
    rw [Finset.mem_coe, hmemA] at hq hr; rw [hq.1, hr.1]) e) hp'
  rw [sideRank, sideRank, h₁, h₂, card_union_of_disjoint
    ((hdisj n).mono_right (image_subset_image (filter_subset _ _))),
    Finset.card_image_of_injective _ hopp.injective, hA, ← hA n]
  omega

end Rank

namespace SurfaceGluing.IsNormal

variable {G : SurfaceGluing S} {T : IdealTriangulation S}
  {Tp : ∀ k, IdealTriangulation (G.piece k)} {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges}
  {α : Tangle S.punctured} {β : ∀ k, Tangle (G.piece k).punctured}

open Finset in
/-- The ends over the sides of the faces can be put in the places of the colouring so that arcs
and gluings reverse the places. -/
theorem exists_sidePlaces (h : G.IsNormal Tp α β) (htri : ∀ k, (G.piece k).IsIdealTriangle)
    (hG : G.IsCompatible T Tp π) {c : Fin T.numFaces × Fin 3 → ℕ}
    (hc : T.IsNormalWithColour α c) :
    ∃ (K : Fin T.numFaces ≃ Fin G.numPieces) (E : ∀ f, Fin 3 ≃ Fin (Tp (K f)).numEdges)
      (place : ∀ l : Fin T.numFaces × Fin 3, Fin (sideCount c l) ≃
        {p : (β (K l.1)).End // (Tp (K l.1)).endEdge (β (K l.1)) p = E l.1 l.2}),
      (∀ f m, π (K f) (E f m) = T.side f m) ∧
      (∀ f f₀, ∃ d, ∀ m, E f m = (Tp (K f)).side f₀ (m + d)) ∧
      (∀ k l, k ≠ l → T.side k.1 k.2 = T.side l.1 l.2 →
        ∀ (p : Fin (sideCount c k)) (q : Fin (sideCount c l)),
          (p : ℕ) + q + 1 = sideCount c k →
          G.thickProj (K k.1) ((β (K k.1)).endPoint (place k p).1).proj =
            G.thickProj (K l.1) ((β (K l.1)).endPoint (place l q).1).proj) ∧
      (∀ k (p : Fin (sideCount c k)) (q : Fin (sideCount c (nextSide k))), (p : ℕ) < c k →
        (p : ℕ) + q + 1 = sideCount c (nextSide k) →
        (place (nextSide k) q).1 = ((place k p).1.1, !(place k p).1.2)) ∧
      (∀ f, ∃ x, (G.proj (K f) x : S.carrier) ∈ T.openFace f) ∧
      (∀ l, ∃ s : Fin (sideCount c l) → ℝ, StrictAnti s ∧ ∀ p, s p ∈ Ioo (0 : ℝ) 1 ∧
        (G.proj (K l.1) ((β (K l.1)).endPoint (place l p).1).proj.1 : S.carrier) =
          T.face l.1 (sidePath l.2 (s p))) ∧
      ∀ l (p q : Fin (sideCount c l)), p < q →
        (G.piece (K l.1)).BoundaryPrecedes ((β (K l.1)).endPoint (place l q).1).proj.1.1
          ((β (K l.1)).endPoint (place l p).1).proj.1.1 := by
  classical
  obtain ⟨K, ψ, E, hK⟩ := exists_pieces_over_faces htri hG
  choose u hu hd hcov hend using fun f =>
    h.exists_liftedFaceArcs htri hG (hK f).1 (hK f).2.1 (hK f).2.2.1
  choose m s hs hm hus hpt using fun f (p : (β (K f)).End) => hend f p.1 p.2
  replace hm : ∀ f p, (Tp (K f)).endEdge (β (K f)) p = E f (m f p) := hm
  have hb : ∀ k e, ((Tp k).edge e).IsBoundary := fun k e => edge_isBoundary htri k e
  have hπ : ∀ f n, π (K f) (E f n) = T.side f n := fun f n => ((hK f).2.2.1 n).1
  have hmem : ∀ f p, sidePath (m f p) (s f p) ∈ stdTriangleSide (m f p) := fun f p =>
    (sidePath_image _).subset (mem_image_of_mem _ (hs f p))
  have hiff : ∀ f n p, (Tp (K f)).endEdge (β (K f)) p = E f n ↔ m f p = n := fun f n p =>
    ⟨fun e => (E f).injective ((hm f p).symm.trans e), fun e => e ▸ hm f p⟩
  let τ : ∀ f, (β (K f)).End → ℝ := fun f p => 1 - s f p
  have hinj : ∀ f p q, m f p = m f q → τ f p = τ f q → p = q := fun f p q em es => by
    have e : u f p.1 (endTime p.2) = u f q.1 (endTime q.2) := by
      rw [hus, hus, em, show s f p = s f q from sub_right_injective es]
    have e₁ : p.1 = q.1 := by_contra fun hne => (hd f hne).notMem_of_mem_left
      (mem_image_of_mem _ (endTime_mem p.2)) (e ▸ mem_image_of_mem _ (endTime_mem q.2))
    rw [← e₁] at e
    have e₂ := (hu f p.1).injOn (endTime_mem _) (endTime_mem _) e
    refine Prod.ext e₁ ?_
    generalize p.2 = x, q.2 = y at e₂
    cases x <;> cases y <;> simp [endTime] at e₂ ⊢
  let opp : ∀ f, (β (K f)).End → (β (K f)).End := fun f p => (p.1, !p.2)
  have hopp : ∀ f, Involutive (opp f) := fun f p => by simp [opp]
  have hne : ∀ f p, m f (opp f p) ≠ m f p := fun f p e => by
    have e' : (Tp (K f)).endEdge (β (K f)) (opp f p) = (Tp (K f)).endEdge (β (K f)) p := by
      rw [hm, hm, e]
    obtain ⟨i, _ | _⟩ := p
    exacts [h.endEdge_ne _ i e'.symm, h.endEdge_ne _ i e']
  have hcard : ∀ f n, #{p | m f p = n} = sideCount c (f, n) := fun f n => by
    have e := hc.crossingCount_side (f, n)
    rw [show T.gluing.side (f, n).1 (f, n).2 = π (K f) (E f n) from (hπ f n).symm,
      h.crossingCount_eq_card hb hG] at e
    simp only [hiff] at e
    rw [sideTotal] at e
    rw [sideCount]
    exact_mod_cast e
  -- the arcs do not interleave
  have hdist : ∀ f p q, m f q = m f p → τ f p ≠ τ f q → p.1 ≠ q.1 := fun f p q em hτ e => by
    obtain ⟨i, x⟩ := p
    obtain ⟨j, y⟩ := q
    obtain rfl : i = j := e
    by_cases hxy : x = y
    · exact hτ (by rw [hxy])
    · obtain rfl : y = !x := by revert hxy; cases x <;> cases y <;> simp
      exact hne f (i, x) em
  have hcross : ∀ f p q (i j : Fin 3), m f q = m f p → m f (opp f p) = m f p + i →
      m f (opp f q) = m f p + j → i ≠ 0 → s f p < s f q →
      (i : ℕ) + s f (opp f p) < (j : ℕ) + s f (opp f q) → False :=
    fun f p q i j hq hi hj hi0 hlt hlt' => (hu f p.1).false_of_interleaved (hu f q.1)
      (hd f (hdist f p q hq fun e => hlt.ne (sub_right_injective e)))
      (hs f p) (hs f _) (hs f q) (hs f _) (hus f p) (hi ▸ hus f (opp f p))
      (hq ▸ hus f q) (hj ▸ hus f (opp f q)) hi0 hlt hlt'
  have hfirst : ∀ f p q, m f q = m f p → m f (opp f p) = m f p + 1 →
      m f (opp f q) = m f p + 2 → τ f p < τ f q := fun f p q hq hp1 hq2 => by
    refine lt_of_not_ge fun hle => ?_
    rcases hle.lt_or_eq with hlt | heq
    · refine hcross f p q 1 2 hq hp1 hq2 (by decide) (sub_lt_sub_iff_left 1 |>.1 hlt) ?_
      norm_num
      linarith [(hs f (opp f p)).2, (hs f (opp f q)).1]
    · rw [hinj f q p hq heq, hp1] at hq2
      exact (show ∀ n : Fin 3, n + 1 ≠ n + 2 by decide) _ hq2
  have hanti : ∀ f p q, m f q = m f p → m f (opp f p) = m f p + 1 →
      m f (opp f q) = m f p + 1 → τ f p < τ f q → τ f (opp f q) < τ f (opp f p) :=
    fun f p q hq hp1 hq1 hlt => by
      refine lt_of_not_ge fun hle => ?_
      rcases hle.lt_or_eq with hlt' | heq
      · refine hcross f q p 1 1 hq.symm (by rw [hq1, hq]) (by rw [hp1, hq]) (by decide)
          (sub_lt_sub_iff_left 1 |>.1 hlt) ?_
        have := sub_lt_sub_iff_left 1 |>.1 hlt'
        linarith
      · have := hinj f _ _ (hp1.trans hq1.symm) heq
        exact hlt.ne (congrArg _ ((hopp f).injective this))
  -- the places
  let rk : ∀ f, (β (K f)).End → ℕ := fun f => sideRank (m f) (τ f)
  have hrk : ∀ f n p, m f p = n → rk f p < sideCount c (f, n) := fun f n p e => by
    rw [← hcard, ← e]
    exact sideRank_lt_card p
  let e : ∀ l : Fin T.numFaces × Fin 3,
      {p : (β (K l.1)).End // (Tp (K l.1)).endEdge (β (K l.1)) p = E l.1 l.2} →
        Fin (sideCount c l) := fun l p => ⟨rk l.1 p.1, hrk l.1 l.2 p.1 ((hiff _ _ _).1 p.2)⟩
  have he : ∀ l, Bijective (e l) := fun l => by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun p q epq => Subtype.ext
      (sideRank_injOn (hinj l.1) ?_ (congrArg Fin.val epq)), ?_⟩
    · rw [(hiff _ _ _).1 p.2, (hiff _ _ _).1 q.2]
    · rw [Fintype.card_subtype, Fintype.card_fin]
      simp only [hiff]
      exact hcard l.1 l.2
  let place := fun l => (Equiv.ofBijective _ (he l)).symm
  have hplace : ∀ l p, rk l.1 (place l p).1 = p := fun l p =>
    congrArg Fin.val ((Equiv.ofBijective _ (he l)).apply_symm_apply p)
  have hmplace : ∀ l p, m l.1 (place l p).1 = l.2 := fun l p => (hiff _ _ _).1 (place l p).2
  -- two sides on an edge have opposite places
  have hglue : ∀ k l, k ≠ l → T.side k.1 k.2 = T.side l.1 l.2 →
      ∀ (p : Fin (sideCount c k)) (q : Fin (sideCount c l)), (p : ℕ) + q + 1 = sideCount c k →
        G.thickProj (K k.1) ((β (K k.1)).endPoint (place k p).1).proj =
          G.thickProj (K l.1) ((β (K l.1)).endPoint (place l q).1).proj := by
    intro k l hkl hside p q hpq
    obtain ⟨φ, hφc, hφm, hφe, hφs, hφd⟩ := T.exists_side_parameter_monotone k.1 k.2
    obtain ⟨χ, hχc, hχm, hχe, hχs, hχd⟩ := T.exists_side_parameter_monotone l.1 l.2
    have key := T.parameter_eq_of_side_eq hkl hside hφc hφm hφe hφs hφd hχc hχm hχe hχs
      hχd
    let pt : ∀ f, (β (K f)).End → S.carrier := fun f a =>
      (G.proj (K f) ((β (K f)).endPoint a).proj.1 : S.carrier)
    have hφpt : ∀ a, m k.1 a = k.2 → pt k.1 a = T.edge (T.side k.1 k.2) (φ (s k.1 a)) :=
      fun a ha => by rw [hφe _ (Ioo_subset_Icc_self (hs _ _)), ← ha, hpt]
    have hχpt : ∀ a, m l.1 a = l.2 → pt l.1 a = T.edge (T.side k.1 k.2) (χ (s l.1 a)) :=
      fun a ha => by rw [hside, hχe _ (Ioo_subset_Icc_self (hs _ _)), ← ha, hpt]
    have hinjpt : ∀ f a b, m f a = m f b → pt f a = pt f b → a = b := fun f a b em ept => by
      refine hinj f a b em (congrArg (1 - ·) (sidePath_injective (m f b) ?_))
      exact (T.face_side f _).injOn (em ▸ hmem f a) (hmem f b)
        (by rw [← em, hpt, em, hpt]; exact ept)
    have hrev : ∀ a a' b b', m k.1 a = k.2 → m k.1 a' = k.2 → m l.1 b = l.2 → m l.1 b' = l.2 →
        pt k.1 a = pt l.1 b → pt k.1 a' = pt l.1 b' → τ k.1 a < τ k.1 a' →
        τ l.1 b' < τ l.1 b := fun a a' b b' ha ha' hb hb' eab eab' hlt => by
      rw [hφpt a ha, hχpt b hb] at eab
      rw [hφpt a' ha', hχpt b' hb'] at eab'
      have eb := (T.edge _).injOn (hφm (hs _ _)) (hχm (hs _ _)) eab
      have eb' := (T.edge _).injOn (hφm (hs _ _)) (hχm (hs _ _)) eab'
      have hlt' : s k.1 a' < s k.1 a := sub_lt_sub_iff_left 1 |>.1 hlt
      refine sub_lt_sub_iff_left 1 |>.2 ?_
      rcases hφd with ⟨hφ, h0, -⟩ | ⟨hφ, h0, -⟩ <;> rcases hχd with ⟨hχ, -, h1⟩ | ⟨hχ, -, h1⟩
      · simp [h0, h1] at key
      · have := hφ (hs _ _) (hs _ _) hlt'
        rw [eb, eb'] at this
        exact (hχ.lt_iff_gt (hs _ _) (hs _ _)).1 this
      · have := hφ (hs _ _) (hs _ _) hlt'
        rw [eb, eb'] at this
        exact (hχ.lt_iff_lt (hs _ _) (hs _ _)).1 this
      · simp [h0, h1] at key
    have hsame : ∀ y, #{a | m k.1 a = k.2 ∧ pt k.1 a ∈ ({y} : Set S.carrier)} =
        #{a | m l.1 a = l.2 ∧ pt l.1 a ∈ ({y} : Set S.carrier)} := fun y => by
      have e₁ := h.ncard_crossings_inter hb hG {y} (K k.1) (E k.1 k.2)
      have e₂ := h.ncard_crossings_inter hb hG {y} (K l.1) (E l.1 l.2)
      simp only [hiff] at e₁ e₂
      rw [hπ] at e₁ e₂
      rw [hside] at e₁
      convert e₁.symm.trans e₂
    have hf : ∀ a, m k.1 a = k.2 → ∃ b, m l.1 b = l.2 ∧ pt l.1 b = pt k.1 a := fun a ha => by
      obtain ⟨b, hb⟩ := card_pos.1
        (show 0 < #{b | m l.1 b = l.2 ∧ pt l.1 b ∈ ({pt k.1 a} : Set S.carrier)} by
          rw [← hsame]; exact card_pos.2 ⟨a, by simp [ha]⟩)
      exact ⟨b, (Finset.mem_filter.1 hb).2⟩
    have hg : ∀ b, m l.1 b = l.2 → ∃ a, m k.1 a = k.2 ∧ pt k.1 a = pt l.1 b := fun b hb => by
      obtain ⟨a, ha⟩ := card_pos.1
        (show 0 < #{a | m k.1 a = k.2 ∧ pt k.1 a ∈ ({pt l.1 b} : Set S.carrier)} by
          rw [hsame]; exact card_pos.2 ⟨b, by simp [hb]⟩)
      exact ⟨a, (Finset.mem_filter.1 ha).2⟩
    set a := (place k p).1
    have ha : m k.1 a = k.2 := hmplace k p
    obtain ⟨b, hb', eab⟩ := hf a ha
    -- the ranks are opposite
    have hrkb : rk l.1 b = #{a' ∈ ({a' | m k.1 a' = k.2} : Finset _) | τ k.1 a < τ k.1 a'} := by
      choose g hg₁ hg₂ using hf
      refine (Finset.card_bij (fun a' ha' => g a' (by simpa using (Finset.mem_filter.1 ha').1))
        (fun a' ha' => ?_) (fun x hx y hy exy => ?_) fun b' hb'' => ?_).symm
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_filter] at ha' ⊢
        exact ⟨by rw [hg₁, hb'], hrev a a' b _ ha ha'.1 hb' (hg₁ _ _) eab.symm (hg₂ _ _).symm
          ha'.2⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_filter] at hx hy
        exact hinjpt k.1 x y (hx.1.trans hy.1.symm) (by rw [← hg₂ x hx.1, ← hg₂ y hy.1, exy])
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb''
        obtain ⟨a', ha', ea'⟩ := hg b' (hb''.1.trans hb')
        have hlt : τ k.1 a < τ k.1 a' := lt_of_not_ge fun hle => by
          rcases hle.lt_or_eq with hlt | heq
          · exact hb''.2.not_gt (hrev a' a b' b ha' ha (hb''.1.trans hb') hb' ea' eab.symm hlt)
          · rw [hinj k.1 a' a (ha'.trans ha.symm) heq, ← eab] at ea'
            exact hb''.2.ne (congrArg _ (hinjpt l.1 b' b hb''.1 ea'.symm))
        exact ⟨a', by simp [ha', hlt],
          hinjpt l.1 _ b' ((hg₁ _ _).trans (hb''.1.trans hb').symm) ((hg₂ _ _).trans ea')⟩
    have hsum := card_lt_add_card_lt (τ := τ k.1) ({a' | m k.1 a' = k.2} : Finset _)
      (fun x hx y hy => hinj k.1 x y (by simp at hx hy; rw [hx, hy])) (p := a) (by simp [ha])
    rw [← hrkb, hcard, show #{a' ∈ ({a' | m k.1 a' = k.2} : Finset _) | τ k.1 a' < τ k.1 a} =
      rk k.1 a by simp only [rk, sideRank, ha, Finset.filter_filter]] at hsum
    have hqb : (place l q).1 = b := sideRank_injOn (hinj l.1)
      ((hmplace l q).trans hb'.symm) (by
        show rk l.1 _ = rk l.1 b
        rw [hplace]
        have := hplace k p
        change rk k.1 a = p at this
        simp only [Prod.mk.eta] at hsum
        omega)
    have hmemα : ∀ f x, G.thickProj (K f) ((β (K f)).endPoint x).proj ∈ α.image := fun f x =>
      ⟨_, (h.isPreimage (K f)).subset ((β (K f)).endPoint_mem_support x), rfl⟩
    rw [hqb]
    exact h.isEmbeddedDiagram.injOn_fst (hmemα k.1 a) (hmemα l.1 b) (Subtype.ext eab.symm)
  have hanti' : ∀ l (p q : Fin (sideCount c l)), p < q →
      s l.1 (place l q).1 < s l.1 (place l p).1 := fun l p q hpq => by
    refine lt_of_not_ge fun hle => hpq.not_ge ?_
    show (q : ℕ) ≤ p
    rw [← hplace l p, ← hplace l q]
    refine card_le_card fun r => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmplace]
    exact fun ⟨h₁, h₂⟩ => ⟨h₁, h₂.trans_le (sub_le_sub_left hle 1)⟩
  have hend' : ∀ l p, ((β (K l.1)).endPoint (place l p).1).proj.1 =
      ψ l.1 (sidePath l.2 (s l.1 (place l p).1)) := fun l p => by
    have hmem' := hmem l.1 (place l p).1
    rw [hmplace] at hmem'
    refine injOn_proj_edge hb hG (E l.1 l.2) ((Tp _).endEdge_eq_iff.1 (place l p).2)
      (((hK l.1).2.2.1 _).2 _ hmem') ?_
    refine (hpt l.1 (place l p).1).symm.trans ?_
    rw [hmplace]
    exact ((hK l.1).2.1 _ (stdTriangleSide_subset_truncatedTriangle _ hmem')).symm
  refine ⟨K, E, place, hπ, fun f => (hK f).2.2.2, hglue, ?_, fun f => ?_, fun l => ?_,
    fun l p q hpq => ?_⟩
  · -- the arcs at a corner
    intro k p q hpc hpq
    set a := (place k p).1
    have ha : m k.1 a = k.2 := hmplace k p
    obtain ⟨hside, hsum⟩ := side_opp_and_sideRank_opp (hopp k.1) (hne k.1) (hinj k.1)
      (hfirst k.1) (hanti k.1) (fun n => c (k.1, n))
      (fun n => by rw [hcard, sideCount, prevSide]) (p := a) (by
        show rk k.1 a < c (k.1, m k.1 a)
        rw [ha, hplace]
        exact hpc)
    refine sideRank_injOn (hinj k.1) ((hmplace (nextSide k) q).trans ?_) ?_
    · rw [hside, ha]
      rfl
    · show rk (nextSide k).1 _ = rk k.1 (opp k.1 a)
      rw [hplace]
      have := hplace k p
      change sideRank (m k.1) (τ k.1) a = p at this
      rw [ha] at hsum
      have hT : sideCount c (nextSide k) = c (k.1, k.2 + 1) + c (k.1, k.2) := sideCount_nextSide k
      simp only [rk]
      omega
  · obtain ⟨z, hz⟩ : stdTriangleInterior.Nonempty :=
      ⟨EuclideanSpace.single (0 : Fin 2) (1 / 4) + EuclideanSpace.single (1 : Fin 2) (1 / 4), by
        norm_num [stdTriangleInterior]⟩
    exact ⟨ψ f z, z, hz, ((hK f).2.1 z (stdTriangleInterior_subset_truncatedTriangle hz)).symm⟩
  · exact ⟨fun p => s l.1 (place l p).1, hanti' l, fun p => ⟨hs _ _, by rw [← hpt, hmplace]⟩⟩
  · rw [hend', hend']
    exact boundaryPrecedes_lift htri hG (hK l.1).1 (hK l.1).2.1 (fun n => ((hK l.1).2.2.1 n).2)
      (hK l.1).2.2.2 l.2 (hs _ _) (hs _ _) (hanti' l p q hpq)

end SurfaceGluing.IsNormal

end Canon

end
