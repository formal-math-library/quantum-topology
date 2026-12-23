import Canon.Other.Proofs.Lemmas.Skein.BandModel.Walk
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.ChainBands
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.GraphModels
import Mathlib.Data.Fintype.Sum

/-!
# The band graph of a graph model

The squares of the ends and of the vertices without ends, joined by the bands of the edges and by
the bands between neighbouring ends, form a band graph in the middle surface. Contracting the
bands between neighbours gives back the graph of the model, so the band graph is connected with it
and has the same first Betti number, and its states are counted by those of the model at a
proportional level.
-/

noncomputable section

open scoped Manifold ContDiff
open Set Relation

namespace Canon.Skein

open BandModel (Plane BandData IsBandGraph)
open EdgeContraction (EdgeStep)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M}

namespace GraphModel

variable (Γ : GraphModel o)

/-- The squares: one for each end and one for each vertex without ends. -/
abbrev Square : Type := (Γ.Edge × Bool) ⊕ {v : Γ.Vertex // ∀ a, Γ.endPoint a ≠ v}

/-- The ends followed by another end at their vertex in increasing direction. -/
abbrev Link : Type :=
  {a : Γ.Edge × Bool // ∃ b, Γ.endPoint b = Γ.endPoint a ∧ Γ.portAngle a < Γ.portAngle b}

/-- The bands: one for each edge and one for each end with a following end. -/
abbrev Band : Type := Γ.Edge ⊕ Γ.Link

/-- An end with a following end has a next one. -/
lemma exists_isNeighbour (a : Γ.Link) : ∃ b, Γ.IsNeighbour a b := by
  classical
  obtain ⟨b₀, hb₀, hlt⟩ := a.2
  obtain ⟨b, hb, hmin⟩ := (Finset.univ.filter fun c =>
    Γ.endPoint c = Γ.endPoint a ∧ Γ.portAngle a < Γ.portAngle c).exists_min_image Γ.portAngle
      ⟨b₀, by simp [hb₀, hlt]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb hmin
  exact ⟨b, hb.1.symm, hb.2, fun c hc hc' => hmin c ⟨hc, hc'⟩⟩

/-- The end following an end at its vertex. -/
def nextEnd (a : Γ.Link) : Γ.Edge × Bool := (Γ.exists_isNeighbour a).choose

/-- The following end is the next one. -/
lemma isNeighbour_nextEnd (a : Γ.Link) : Γ.IsNeighbour a (Γ.nextEnd a) :=
  (Γ.exists_isNeighbour a).choose_spec

/-- The chart of a square. -/
def squareChart : Γ.Square → Plane → Γ.middleSurface :=
  Sum.elim Γ.endSquare fun v => Γ.centralSquare v

/-- The chart of a band. -/
def bandChart : Γ.Band → Plane → Γ.middleSurface :=
  Sum.elim Γ.edgeBand fun a => Γ.chainBand a (Γ.nextEnd a)

/-- The first (`false`) and the last (`true`) square of a band. -/
def bandEnd : Γ.Band × Bool → Γ.Square
  | (.inl e, s) => .inl (e, s)
  | (.inr a, false) => .inl a
  | (.inr a, true) => .inl (Γ.nextEnd a)

/-- The length of a band. -/
def bandLength : Γ.Band → ℝ := Sum.elim (fun _ => 58) fun a => Γ.chainLength a (Γ.nextEnd a)

open Classical in
/-- The numbering of the squares. -/
def squareIndex : Γ.Square ≃ Fin (Fintype.card Γ.Square) := Fintype.equivFin _

open Classical in
/-- The numbering of the bands. -/
def bandIndex : Γ.Band ≃ Fin (Fintype.card Γ.Band) := Fintype.equivFin _

open Classical in
/-- The band graph of a graph model. -/
def bandGraph : BandData Γ.middleSurface where
  numVertices := Fintype.card Γ.Square
  numEdges := Fintype.card Γ.Band
  disc k := Γ.squareChart (Γ.squareIndex.symm k)
  band k := Γ.bandChart (Γ.bandIndex.symm k)
  src k := Γ.squareIndex (Γ.bandEnd (Γ.bandIndex.symm k, false))
  tgt k := Γ.squareIndex (Γ.bandEnd (Γ.bandIndex.symm k, true))
  srcSide k := Sum.elim (fun _ => 0) (fun _ => 1) (Γ.bandIndex.symm k)
  tgtSide k := Sum.elim (fun _ => 0) (fun _ => 3) (Γ.bandIndex.symm k)
  width := 1 / 2
  length k := Γ.bandLength (Γ.bandIndex.symm k)

/-- The squares are disjoint. -/
lemma eq_of_squareChart_eq {x y : Γ.Square} {p q : Plane} (hp : p ∈ BandModel.vertexBox)
    (hq : q ∈ BandModel.vertexBox) (h : Γ.squareChart x p = Γ.squareChart y q) : x = y := by
  rcases x with a | ⟨v, hv⟩ <;> rcases y with b | ⟨w, hw⟩
  · rcases Γ.glued_of_pieceAt_eq (Γ.squareCoord_mem a hp) (Γ.squareCoord_mem b hq) h with
      ⟨hab, hpq⟩ | ⟨e, s, he, -⟩ | ⟨e, s, he, -⟩
    · exact congrArg _ (Γ.eq_of_squareCoord_eq (Sum.inl.inj hab) hp hq hpq).1
    all_goals exact absurd he (by simp)
  · rcases Γ.glued_of_pieceAt_eq (Γ.squareCoord_mem a hp) (Γ.centralSquare_mem w hq) h with
      ⟨hab, -⟩ | ⟨e, s, he, -⟩ | ⟨e, s, he, -⟩
    · exact absurd (Sum.inl.inj hab) (hw a)
    all_goals exact absurd he (by simp)
  · rcases Γ.glued_of_pieceAt_eq (Γ.centralSquare_mem v hp) (Γ.squareCoord_mem b hq) h with
      ⟨hab, -⟩ | ⟨e, s, he, -⟩ | ⟨e, s, he, -⟩
    · exact absurd (Sum.inl.inj hab).symm (hv b)
    all_goals exact absurd he (by simp)
  · rcases Γ.glued_of_pieceAt_eq (Γ.centralSquare_mem v hp) (Γ.centralSquare_mem w hq) h with
      ⟨hab, -⟩ | ⟨e, s, he, -⟩ | ⟨e, s, he, -⟩
    · exact congrArg _ (Subtype.ext (Sum.inl.inj hab))
    all_goals exact absurd he (by simp)

/-- The bands are disjoint. -/
lemma eq_of_bandChart_eq {x y : Γ.Band} {p q : Plane}
    (hp : p ∈ BandModel.bandBox (Γ.bandLength x)) (hq : q ∈ BandModel.bandBox (Γ.bandLength y))
    (h : Γ.bandChart x p = Γ.bandChart y q) : x = y := by
  rcases x with e | a <;> rcases y with e' | a'
  · exact congrArg _ (Γ.eq_of_edgeBand_eq hp hq h).1
  · exact absurd h.symm ((Γ.isNeighbour_nextEnd a').chainBand_ne_edgeBand hq hp)
  · exact absurd h ((Γ.isNeighbour_nextEnd a).chainBand_ne_edgeBand hp hq)
  · exact congrArg _ (Subtype.ext ((Γ.isNeighbour_nextEnd a).eq_of_chainBand_eq
      (Γ.isNeighbour_nextEnd a') hp hq h).1)

/-- A band meets the squares only at its ends. -/
lemma bandChart_square {x : Γ.Band} {y : Γ.Square} {p q : Plane}
    (hp : p ∈ BandModel.bandBox (Γ.bandLength x)) (hq : q ∈ BandModel.vertexSquare)
    (h : Γ.bandChart x p = Γ.squareChart y q) :
    (p 0 ≤ 0 ∧ y = Γ.bandEnd (x, false)) ∨
      (Γ.bandLength x ≤ p 0 ∧ y = Γ.bandEnd (x, true)) := by
  have hq' : q ∈ BandModel.vertexBox := fun i => (hq i).trans_lt (by norm_num)
  rcases x with e | a <;> rcases y with b | ⟨v, hv⟩
  · simpa [bandEnd, bandLength] using Γ.edgeBand_square hp hq h
  · obtain ⟨s, rfl, -⟩ := Γ.exists_of_edgeBand_eq_pieceAt hp (Γ.centralSquare_mem v hq') h
    exact absurd rfl (hv (e, s))
  · simpa [bandEnd, bandLength] using (Γ.isNeighbour_nextEnd a).chainBand_square hp hq h
  · rcases Γ.glued_of_pieceAt_eq ((Γ.isNeighbour_nextEnd a).chainCoord_mem hp)
      (Γ.centralSquare_mem v hq') h with ⟨hab, -⟩ | ⟨e, s, he, -⟩ | ⟨e, s, he, -⟩
    · exact absurd (Sum.inl.inj hab) (hv a)
    all_goals exact absurd he (by simp)

/-- The band graph of a graph model is one. -/
theorem isBandGraph_bandGraph : IsBandGraph Γ.middleOrientation Γ.bandGraph where
  width_pos := by norm_num [bandGraph]
  width_le := le_rfl
  one_le_length k := by
    show 1 ≤ Γ.bandLength (Γ.bandIndex.symm k)
    rcases Γ.bandIndex.symm k with e | a
    · norm_num [bandLength]
    · have := (Γ.isNeighbour_nextEnd a).six_lt_length
      simp [bandLength]
      linarith
  disc_patch k := by
    show BandModel.IsPositivePatch _ _ (Γ.squareChart (Γ.squareIndex.symm k))
    rcases Γ.squareIndex.symm k with a | v
    exacts [Γ.isPositivePatch_endSquare a, Γ.isPositivePatch_centralSquare v]
  disc_disjoint := by
    rintro k k' hne
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h⟩
    exact hne (Γ.squareIndex.symm.injective (Γ.eq_of_squareChart_eq hp hq h.symm))
  band_patch k := by
    show BandModel.IsPositivePatch _ (BandModel.bandBox (Γ.bandLength _))
      (Γ.bandChart (Γ.bandIndex.symm k))
    rcases Γ.bandIndex.symm k with e | a
    exacts [Γ.isPositivePatch_edgeBand e, (Γ.isNeighbour_nextEnd a).isPositivePatch_chainBand]
  band_disjoint := by
    rintro k k' hne
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h⟩
    exact hne (Γ.bandIndex.symm.injective (Γ.eq_of_bandChart_eq hp hq h.symm))
  band_start k p hp h := by
    change p ∈ BandModel.bandBox (Γ.bandLength _) at hp
    show Γ.bandChart _ p = Γ.squareChart (Γ.squareIndex.symm (Γ.squareIndex _)) _
    rw [Equiv.symm_apply_apply]
    generalize hx : Γ.bandIndex.symm k = x at hp
    simp only [bandGraph, hx]
    rcases x with e | a
    exacts [Γ.edgeBand_start e hp h, (Γ.isNeighbour_nextEnd a).chainBand_start h]
  band_end k p hp h := by
    change p ∈ BandModel.bandBox (Γ.bandLength _) at hp
    change Γ.bandLength _ - 1 / 2 < p 0 at h
    show Γ.bandChart _ p = Γ.squareChart (Γ.squareIndex.symm (Γ.squareIndex _)) _
    rw [Equiv.symm_apply_apply]
    generalize hx : Γ.bandIndex.symm k = x at hp h
    simp only [bandGraph, hx]
    rcases x with e | a
    exacts [Γ.edgeBand_end e hp h, (Γ.isNeighbour_nextEnd a).chainBand_end h]
  band_square k v p hp := by
    rintro ⟨q, hq, h⟩
    refine (Γ.bandChart_square hp hq h.symm).imp (And.imp_right fun he => ?_)
      (And.imp_right fun he => ?_) <;>
      exact Γ.squareIndex.eq_symm_apply.1 he.symm |>.symm

/-! ## The graph of the band graph -/

/-- The vertex of a square. -/
def squareVertex : Γ.Square → Γ.Vertex := Sum.elim Γ.endPoint Subtype.val

/-- Every vertex has a square. -/
lemma squareVertex_surjective : Function.Surjective Γ.squareVertex := fun v => by
  by_cases h : ∃ a, Γ.endPoint a = v
  · exact h.elim fun a ha => ⟨.inl a, ha⟩
  · exact ⟨.inr ⟨v, fun a ha => h ⟨a, ha⟩⟩, rfl⟩

/-- The squares at the sides of a band of the band graph. -/
lemma sideSquare_bandIndex (x : Γ.Band) (s : Bool) :
    Γ.bandGraph.sideSquare (Γ.bandIndex x, s) = Γ.squareIndex (Γ.bandEnd (x, s)) := by
  cases s <;> simp [BandData.sideSquare, bandGraph]

/-- The squares at one vertex are joined by a short walk along bands between its ends. -/
theorem exists_walk_of_squareVertex_eq {x y : Γ.Square}
    (h : Γ.squareVertex x = Γ.squareVertex y) :
    ∃ l, Γ.bandGraph.IsWalk (Γ.squareIndex x) l (Γ.squareIndex y) ∧
      l.length ≤ 2 * Fintype.card Γ.Edge ∧
      ∀ d ∈ l, ∃ a : Γ.Link, d.1 = Γ.bandIndex (.inr a) ∧ Γ.endPoint a = Γ.squareVertex x := by
  classical
  have up : ∀ n, ∀ a b : Γ.Edge × Bool, Γ.endPoint a = Γ.endPoint b →
      Γ.portAngle a ≤ Γ.portAngle b → (Finset.univ.filter fun c => Γ.endPoint c = Γ.endPoint a ∧
        Γ.portAngle a < Γ.portAngle c).card = n →
      ∃ l, Γ.bandGraph.IsWalk (Γ.squareIndex (.inl a)) l (Γ.squareIndex (.inl b)) ∧
        l.length ≤ n ∧ ∀ d ∈ l, ∃ k : Γ.Link, d.1 = Γ.bandIndex (.inr k) ∧
          Γ.endPoint k = Γ.endPoint a := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro a b hv hle hn
      rcases hle.lt_or_eq with hlt | heq
      · set k : Γ.Link := ⟨a, b, hv.symm, hlt⟩
        obtain ⟨hv', hlt', hnext⟩ := Γ.isNeighbour_nextEnd k
        have hcard : (Finset.univ.filter fun c => Γ.endPoint c = Γ.endPoint (Γ.nextEnd k) ∧
            Γ.portAngle (Γ.nextEnd k) < Γ.portAngle c).card < n := by
          rw [← hn]
          refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun c => ?_).2
            ⟨Γ.nextEnd k, by simp [← hv', hlt', k], by simp⟩)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact fun hc => ⟨hc.1.trans hv'.symm, hlt'.trans hc.2⟩
        obtain ⟨l, hl, hlen, hmem⟩ :=
          ih _ hcard (Γ.nextEnd k) b (hv'.symm.trans hv) (hnext b hv.symm hlt) rfl
        have h₀ := Γ.sideSquare_bandIndex (.inr k) false
        have h₁ := Γ.sideSquare_bandIndex (.inr k) true
        have hl' : Γ.bandGraph.IsWalk (Γ.bandGraph.sideSquare (Γ.bandIndex (.inr k), true)) l
            (Γ.squareIndex (.inl b)) := h₁.symm ▸ hl
        have step := BandData.IsWalk.cons (G := Γ.bandGraph) (Γ.bandIndex (.inr k), false) hl'
        rw [h₀] at step
        refine ⟨_, step, by simp; omega, fun d hd => ?_⟩
        rcases List.mem_cons.1 hd with rfl | hd
        · exact ⟨k, rfl, rfl⟩
        · exact (hmem d hd).imp fun k' hk' => hk'.imp_right fun he => he.trans hv'.symm
      · obtain rfl := Γ.eq_of_portAngle_eq hv heq
        exact ⟨[], .nil _, Nat.zero_le _, by simp⟩
  have hbound : ∀ a : Γ.Edge × Bool, (Finset.univ.filter fun c =>
      Γ.endPoint c = Γ.endPoint a ∧ Γ.portAngle a < Γ.portAngle c).card ≤ 2 * Fintype.card Γ.Edge :=
    fun a => (Finset.card_le_univ _).trans (by simp [mul_comm])
  rcases x with a | ⟨v, hv⟩ <;> rcases y with b | ⟨w, hw⟩ <;> simp [squareVertex] at h
  · rcases le_total (Γ.portAngle a) (Γ.portAngle b) with hab | hab
    · obtain ⟨l, hl, hlen, hmem⟩ := up _ a b h hab rfl
      exact ⟨l, hl, hlen.trans (hbound a), hmem⟩
    · obtain ⟨l, hl, hlen, hmem⟩ := up _ b a h.symm hab rfl
      refine ⟨_, hl.reverse, by simpa using hlen.trans (hbound b), fun d hd => ?_⟩
      simp only [List.mem_map, List.mem_reverse] at hd
      obtain ⟨d, hd, rfl⟩ := hd
      exact (hmem d hd).imp fun k hk => hk.imp_right fun he => he.trans h.symm
  · exact absurd h (hw a)
  · exact absurd h.symm (hv b)
  · subst h; exact ⟨[], .nil _, Nat.zero_le _, by simp⟩

/-- The squares at one vertex are joined by bands. -/
lemma reflTransGen_of_squareVertex_eq {x y : Γ.Square}
    (h : Γ.squareVertex x = Γ.squareVertex y) : ReflTransGen (EdgeStep Γ.bandEnd) x y := by
  have key : ∀ {u w l}, Γ.bandGraph.IsWalk u l w →
      ReflTransGen (EdgeStep Γ.bandEnd) (Γ.squareIndex.symm u) (Γ.squareIndex.symm w) := by
    intro u w l hl
    induction hl with
    | nil => exact .refl
    | cons d _ ih =>
      refine ReflTransGen.head ⟨Γ.bandIndex.symm d.1, d.2, ?_, ?_⟩ ih <;>
        refine (Γ.squareIndex.symm_apply_eq.2 ?_).symm <;>
        rw [← sideSquare_bandIndex] <;>
        exact congrArg Γ.bandGraph.sideSquare
          (Prod.ext (Γ.bandIndex.apply_symm_apply d.1).symm rfl)
  obtain ⟨l, hl, -⟩ := Γ.exists_walk_of_squareVertex_eq h
  simpa using key hl

/-- The band graph of a connected graph is connected. -/
theorem reflTransGen_bandEnd (hc : Γ.IsConnectedGraph) (x y : Γ.Square) :
    ReflTransGen (EdgeStep Γ.bandEnd) x y := by
  have key : ∀ v w, ReflTransGen Γ.Adjacent v w → ∀ x y : Γ.Square, Γ.squareVertex x = v →
      Γ.squareVertex y = w → ReflTransGen (EdgeStep Γ.bandEnd) x y := by
    intro v w hvw
    induction hvw with
    | refl => exact fun x y hx hy => Γ.reflTransGen_of_squareVertex_eq (hx.trans hy.symm)
    | tail _ hbc ih =>
      obtain ⟨e, s, h₁, h₂⟩ := hbc
      exact fun x y hx hy => ((ih x (.inl (e, s)) hx h₁).tail ⟨.inl e, s, rfl, rfl⟩).trans
        (Γ.reflTransGen_of_squareVertex_eq (x := .inl (e, !s)) (h₂.trans hy.symm))
  exact key _ _ (hc.2 (Γ.squareVertex x) (Γ.squareVertex y)) x y rfl rfl

open Classical in
/-- The band graph has the first Betti number of the graph. -/
theorem card_band_sub_card_square :
    (Fintype.card Γ.Band : ℤ) - Fintype.card Γ.Square =
      (Fintype.card Γ.Edge : ℤ) - Fintype.card Γ.Vertex := by
  let f : {a : Γ.Edge × Bool // ¬∃ b, Γ.endPoint b = Γ.endPoint a ∧
      Γ.portAngle a < Γ.portAngle b} → {v : Γ.Vertex // ¬∀ a, Γ.endPoint a ≠ v} :=
    fun a => ⟨Γ.endPoint a, fun h => h a rfl⟩
  have hf : Function.Bijective f := by
    refine ⟨fun a b h => Subtype.ext ?_, fun ⟨v, hv⟩ => ?_⟩
    · have hv : Γ.endPoint a = Γ.endPoint b := congrArg Subtype.val h
      refine Γ.eq_of_portAngle_eq hv (le_antisymm ?_ ?_) <;> by_contra hlt
      exacts [b.2 ⟨a, hv, not_le.1 hlt⟩, a.2 ⟨b, hv.symm, not_le.1 hlt⟩]
    · push Not at hv
      obtain ⟨a₀, ha₀⟩ := hv
      obtain ⟨a, ha, hmax⟩ := (Finset.univ.filter fun c => Γ.endPoint c = v).exists_max_image
        Γ.portAngle ⟨a₀, by simp [ha₀]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hmax
      exact ⟨⟨a, fun ⟨b, hb, hlt⟩ => (hmax b (hb.trans ha)).not_gt hlt⟩, Subtype.ext ha⟩
  have h₁ := Fintype.card_congr (Equiv.ofBijective f hf)
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl] at h₁
  have h₂ := Fintype.card_subtype_le
    fun a => ∃ b, Γ.endPoint b = Γ.endPoint a ∧ Γ.portAngle a < Γ.portAngle b
  have h₃ := Fintype.card_subtype_le fun v => ∀ a, Γ.endPoint a ≠ v
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool] at h₁ h₂ ⊢
  simp only [← Nat.card_eq_fintype_card] at h₁ h₂ h₃ ⊢
  have h₄ : Nat.card Γ.Link = Nat.card {a : Γ.Edge × Bool //
      ∃ b, Γ.endPoint b = Γ.endPoint a ∧ Γ.portAngle a < Γ.portAngle b} := rfl
  omega

open Classical in
/-- The states of the band graph of a connected graph are at most those of the graph at a
proportional level. -/
theorem exists_stateCount_bandGraph_le (hc : Γ.IsConnectedGraph) :
    ∃ K, ∀ N, TL.stateCount (fun x : Fin Γ.bandGraph.numEdges × Bool =>
      bif x.2 then Γ.bandGraph.tgt x.1 else Γ.bandGraph.src x.1) N ≤ Γ.stateNumber (K * N) := by
  have := hc.1
  have hV := Fintype.card_pos (α := Γ.Vertex)
  have : Nonempty Γ.Square := ⟨(Γ.squareVertex_surjective (Classical.arbitrary _)).choose⟩
  have hS := Fintype.card_pos (α := Γ.Square)
  obtain ⟨hn, K₁, -, h⟩ := TL.chebyshevColours.exists_stateCount_rose
    (Fintype.card Γ.Square - 1) Γ.bandEnd (by omega) (Γ.reflTransGen_bandEnd hc)
  obtain ⟨hn', K, -, h'⟩ := TL.chebyshevColours.exists_stateCount_rose
    (Fintype.card Γ.Vertex - 1) Γ.endPoint (by omega) hc.2
  refine ⟨K, fun N => ?_⟩
  have hg := Γ.card_band_sub_card_square
  have e : Fintype.card Γ.Band - (Fintype.card Γ.Square - 1) =
      Fintype.card Γ.Edge - (Fintype.card Γ.Vertex - 1) := by omega
  rw [TL.stateCount_eq, Nat.cast_le]
  calc TL.chebyshevColours.stateCount (fun x : Fin Γ.bandGraph.numEdges × Bool =>
        bif x.2 then Γ.bandGraph.tgt x.1 else Γ.bandGraph.src x.1) N
      = TL.chebyshevColours.stateCount Γ.bandEnd N :=
        TL.chebyshevColours.stateCount_congr Γ.squareIndex Γ.bandIndex _ _
          (fun x s => by cases s <;> simp [bandGraph]) N
    _ ≤ Γ.stateNumber (K * N) := ((h N).1.trans (e ▸ le_rfl)).trans (h' N).2

end GraphModel

end Canon.Skein
