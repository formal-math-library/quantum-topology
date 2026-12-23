import Canon.Published3.Heegaard.RegionDistance
import Canon.CombinatorialMap.SquareTorus
import Canon.Lemmas.Links3.Heegaard.CurveDiagrams
import Canon.Topology.ThreeManifold.HeegaardFloer.PointedDiagram
import Mathlib.Tactic.LinearCombination

/-!
# Tests for the distance and the badness of regions

The examples are the diagram of the three-sphere on the torus with three crossings, which arises
from the standard diagram with one crossing by pushing the upper circle over the lower one, and
the grids on the torus, which are diagrams with several basepoints. The general facts describe
the distance by chains of arcs that are crossed and compare it with the combinatorial pointed
Heegaard diagrams of the library.
-/

namespace Published3.Heegaard

namespace RegionDistanceTest

variable {D V E F : Type*} [Finite D] (M : CombinatorialMapB D V E F)

/-! ### The distance in terms of chains of crossed arcs -/

/-- The darts of the list are ends of arcs in `β` which are crossed one after the other on a way
from the region `w` to the region `f`: each has the region that is left behind on its left. -/
def IsCrossingChain (β : Set E) : List D → F → F → Prop
  | [], w, f => w = f
  | d :: γ, w, f => M.edge d ∈ β ∧ M.face d = w ∧ IsCrossingChain β γ (M.face (M.flip d)) f

/-- Two different regions are joined in the graph exactly when some arc of `β` has one on its left
and the other on its right. -/
theorem crossingGraph_adj {β : Set E} {f f' : F} :
    (crossingGraph M β).Adj f f' ↔
      f ≠ f' ∧ ∃ d, M.edge d ∈ β ∧ M.face d = f ∧ M.face (M.flip d) = f' := by
  have hflip : ∀ d, M.edge (M.flip d) = M.edge d := fun d =>
    ((M.edge_eq_iff _ _).2 (Or.inr rfl)).symm
  rw [crossingGraph, SimpleGraph.fromRel_adj]
  refine and_congr_right fun _ => ⟨?_, Or.inl⟩
  rintro (h | ⟨d, hd, h1, h2⟩)
  · exact h
  · exact ⟨M.flip d, by rwa [hflip], h2, by rwa [M.flip_flip]⟩

/-- A chain of `n` crossed arcs bounds the distance by `n`. -/
theorem edist_le_of_isCrossingChain {β : Set E} :
    ∀ {γ : List D} {w f : F}, IsCrossingChain M β γ w f →
      (crossingGraph M β).edist w f ≤ γ.length
  | [], w, f, h => by
    have h' : w = f := h
    simp [h']
  | d :: γ, w, f, h => by
    obtain ⟨hd, rfl, hγ⟩ := h
    have ih := edist_le_of_isCrossingChain hγ
    have h1 : (crossingGraph M β).edist (M.face d) (M.face (M.flip d)) ≤ 1 := by
      rw [SimpleGraph.edist_le_one_iff_adj_or_eq, crossingGraph_adj]
      by_cases h : M.face d = M.face (M.flip d)
      · exact Or.inr h
      · exact Or.inl ⟨h, d, hd, rfl, rfl⟩
    calc (crossingGraph M β).edist (M.face d) f
        ≤ (crossingGraph M β).edist (M.face d) (M.face (M.flip d)) +
          (crossingGraph M β).edist (M.face (M.flip d)) f := SimpleGraph.edist_triangle
      _ ≤ 1 + γ.length := add_le_add h1 ih
      _ = ((d :: γ).length : ℕ) := by simp [add_comm]

/-- A walk in the graph of the regions gives a chain of crossed arcs of the same length. -/
theorem exists_isCrossingChain_of_walk {β : Set E} {w f : F} (p : (crossingGraph M β).Walk w f) :
    ∃ γ : List D, γ.length = p.length ∧ IsCrossingChain M β γ w f := by
  induction p with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons h p ih =>
    obtain ⟨γ, hγ, hc⟩ := ih
    obtain ⟨-, d, hd, rfl, rfl⟩ := (crossingGraph_adj M).1 h
    exact ⟨d :: γ, by simp [hγ], hd, rfl, hc⟩

/-- The distance is at most `n` exactly when some chain of at most `n` arcs of `β` leads from a
region with a basepoint to the given one. -/
theorem regionDistance_le_iff {β : Set E} {W : Set F} {f : F} {n : ℕ} :
    regionDistance M β W f ≤ n ↔
      ∃ w ∈ W, ∃ γ : List D, γ.length ≤ n ∧ IsCrossingChain M β γ w f := by
  constructor
  · intro h
    by_contra hn
    push Not at hn
    have h1 : ((n + 1 : ℕ) : ℕ∞) ≤ regionDistance M β W f := by
      refine le_iInf₂ fun w hw => le_iInf fun p => ?_
      obtain ⟨γ, hγ, hc⟩ := exists_isCrossingChain_of_walk M p
      rw [← hγ]
      by_contra hlt
      exact hn w hw γ (by
        rw [not_le, Nat.cast_lt] at hlt
        omega) hc
    have h2 := h1.trans h
    rw [Nat.cast_le] at h2
    omega
  · rintro ⟨w, hw, γ, hγ, hc⟩
    exact (iInf₂_le w hw).trans ((edist_le_of_isCrossingChain M hc).trans (Nat.cast_le.2 hγ))

/-- The regions at distance zero are those with a basepoint. -/
theorem regionDistance_eq_zero_iff {β : Set E} {W : Set F} {f : F} :
    regionDistance M β W f = 0 ↔ f ∈ W := by
  have h := regionDistance_le_iff M (β := β) (W := W) (f := f) (n := 0)
  rw [Nat.cast_zero, nonpos_iff_eq_zero] at h
  rw [h]
  constructor
  · rintro ⟨w, hw, γ, hγ, hc⟩
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hγ)
    exact (show w = f from hc) ▸ hw
  · exact fun hf => ⟨f, hf, [], le_rfl, rfl⟩

/-- The two regions beside an arc of a `β` curve have distances that differ by at most one. -/
theorem regionDistance_face_flip_le {β : Set E} {W : Set F} {d : D} (hd : M.edge d ∈ β) :
    regionDistance M β W (M.face (M.flip d)) ≤ regionDistance M β W (M.face d) + 1 := by
  rw [regionDistance, regionDistance]
  have h1 : (crossingGraph M β).edist (M.face d) (M.face (M.flip d)) ≤ 1 :=
    edist_le_of_isCrossingChain M (γ := [d]) ⟨hd, rfl, rfl⟩
  simp only [ENat.iInf_add]
  exact le_iInf₂ fun w hw => (iInf₂_le w hw).trans
    (SimpleGraph.edist_triangle.trans (add_le_add le_rfl h1))

/-! ### Pointed Heegaard diagrams -/

/-- Two regions of a pointed Heegaard diagram with an arc of a `β` curve between them. -/
def AreBesideBetaArc (H : PointedHeegaardDiagram) (r r' : H.Region) : Prop :=
  ∃ b, (H.betaLeft b = r ∧ H.betaRight b = r') ∨ (H.betaLeft b = r' ∧ H.betaRight b = r)

/-- The map `M` is a cell decomposition with the arcs and regions of the pointed Heegaard diagram
`H`: its edges are the arcs, its faces the regions, and the two faces at an arc of a `β` curve are
the two regions beside that arc. -/
def HasRegionsOf {V : Type*} (H : PointedHeegaardDiagram)
    (M : CombinatorialMapB D V (H.AlphaArc ⊕ H.BetaArc) H.Region) : Prop :=
  ∀ d b, M.edge d = Sum.inr b →
    (H.betaLeft b = M.face d ∧ H.betaRight b = M.face (M.flip d)) ∨
      (H.betaLeft b = M.face (M.flip d) ∧ H.betaRight b = M.face d)

/-- Beside an arc of a `β` curve of the diagram there is a dart of the map that has the first of
the two regions on its left and the second beyond. -/
theorem exists_dart_of_areBesideBetaArc {V : Type*} {H : PointedHeegaardDiagram}
    {M : CombinatorialMapB D V (H.AlphaArc ⊕ H.BetaArc) H.Region} (hM : HasRegionsOf H M)
    {r r' : H.Region} (h : AreBesideBetaArc H r r') :
    ∃ d, M.edge d ∈ Set.range Sum.inr ∧ M.face d = r ∧ M.face (M.flip d) = r' := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨d, hd⟩ := M.edge_surjective (Sum.inr b)
  have hd' : M.edge (M.flip d) = Sum.inr b := by
    rw [← hd, eq_comm, M.edge_eq_iff]
    exact Or.inr rfl
  rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hM d b hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨d, ⟨b, hd.symm⟩, h1.symm, h2.symm⟩
  · exact ⟨M.flip d, ⟨b, hd'.symm⟩, h1.symm, by rw [M.flip_flip, h2]⟩
  · exact ⟨M.flip d, ⟨b, hd'.symm⟩, h2.symm, by rw [M.flip_flip, h1]⟩
  · exact ⟨d, ⟨b, hd.symm⟩, h2.symm, h1.symm⟩

/-- On a pointed Heegaard diagram the distance of a region is at most `n` exactly when it is
reached from the region of a basepoint through at most `n` steps, each across an arc of a `β`
curve. -/
theorem regionDistance_le_iff_of_pointedHeegaardDiagram {V : Type*} (H : PointedHeegaardDiagram)
    (M : CombinatorialMapB D V (H.AlphaArc ⊕ H.BetaArc) H.Region) (hM : HasRegionsOf H M)
    (f : H.Region) (n : ℕ) :
    regionDistance M (Set.range Sum.inr) (Set.range H.basepoint) f ≤ n ↔
      ∃ m ≤ n, ∃ r : ℕ → H.Region, (∃ i, r 0 = H.basepoint i) ∧ r m = f ∧
        ∀ j < m, AreBesideBetaArc H (r j) (r (j + 1)) := by
  rw [regionDistance_le_iff]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, γ, hγ, hc⟩
    refine ⟨γ.length, hγ, ?_⟩
    have key : ∀ (γ : List D) (w : H.Region), IsCrossingChain M (Set.range Sum.inr) γ w f →
        ∃ r : ℕ → H.Region, r 0 = w ∧ r γ.length = f ∧
          ∀ j < γ.length, AreBesideBetaArc H (r j) (r (j + 1)) := by
      intro γ
      induction γ with
      | nil => exact fun w hw => ⟨fun _ => w, rfl, hw, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
      | cons d γ ih =>
        rintro w ⟨⟨b, hb⟩, rfl, hγ⟩
        obtain ⟨r, h0, hl, hr⟩ := ih _ hγ
        refine ⟨fun j => j.casesOn (M.face d) r, rfl, hl, fun j hj => ?_⟩
        cases j with
        | zero =>
          have hb' := hM d b hb.symm
          rw [← h0] at hb'
          exact ⟨b, hb'⟩
        | succ j => exact hr j (Nat.lt_of_succ_lt_succ hj)
    obtain ⟨r, h0, hl, hr⟩ := key γ _ hc
    exact ⟨r, ⟨i, h0⟩, hl, hr⟩
  · rintro ⟨m, hm, r, ⟨i, hi⟩, hf, hr⟩
    refine ⟨_, ⟨i, rfl⟩, ?_⟩
    have key : ∀ (m : ℕ) (r : ℕ → H.Region),
        (∀ j < m, AreBesideBetaArc H (r j) (r (j + 1))) →
          ∃ γ : List D, γ.length = m ∧ IsCrossingChain M (Set.range Sum.inr) γ (r 0) (r m) := by
      intro m
      induction m with
      | zero => exact fun r _ => ⟨[], rfl, rfl⟩
      | succ m ih =>
        intro r hr
        obtain ⟨γ, hγ, hc⟩ := ih (fun j => r (j + 1)) fun j hj => hr (j + 1) (Nat.succ_lt_succ hj)
        obtain ⟨d, hd, h1, h2⟩ := exists_dart_of_areBesideBetaArc hM (hr 0 m.succ_pos)
        exact ⟨d :: γ, by simp [hγ], hd, h1, by rwa [h2]⟩
    obtain ⟨γ, hγ, hc⟩ := key m r hr
    exact ⟨γ, hγ.trans_le hm, by rwa [← hi, ← hf]⟩

/-- On a pointed Heegaard diagram every region has a finite distance. -/
theorem regionDistance_ne_top_of_pointedHeegaardDiagram {V : Type*} (H : PointedHeegaardDiagram)
    (M : CombinatorialMapB D V (H.AlphaArc ⊕ H.BetaArc) H.Region) (hM : HasRegionsOf H M)
    (f : H.Region) : regionDistance M (Set.range Sum.inr) (Set.range H.basepoint) f ≠ ⊤ := by
  have key : ∀ r r', Relation.EqvGen (fun x y => ∃ b, H.betaLeft b = x ∧ H.betaRight b = y) r r' →
      (crossingGraph M (Set.range Sum.inr)).Reachable r r' := by
    intro r r' h
    induction h with
    | rel x y h =>
      obtain ⟨b, rfl, rfl⟩ := h
      obtain ⟨d, hd, h1, h2⟩ := exists_dart_of_areBesideBetaArc hM ⟨b, Or.inl ⟨rfl, rfl⟩⟩
      by_cases hne : H.betaLeft b = H.betaRight b
      · rw [hne]
      · exact ((crossingGraph_adj M).2 ⟨hne, d, hd, h1, h2⟩).reachable
    | refl x => exact SimpleGraph.Reachable.refl x
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ h1 h2 => exact h1.trans h2
  obtain ⟨i, hi, -⟩ := H.existsUnique_alpha f
  have h := SimpleGraph.edist_ne_top_iff_reachable.2 (key _ _ hi).symm
  exact ne_top_of_le_ne_top h (iInf₂_le (H.basepoint i) ⟨i, rfl⟩)

/-! ### Bad regions -/

/-- A region with an even number of sides is bad exactly when its badness is positive. -/
theorem isBadRegion_iff_badness_pos {f : F} (h : Even (sideCount M f)) :
    IsBadRegion M f ↔ 0 < badness M f := by
  have hpos : 0 < sideCount M f := by
    obtain ⟨d, hd⟩ := M.face_surjective f
    have : Nonempty {d // M.face d = f} := ⟨⟨d, hd⟩⟩
    exact Nat.card_pos
  obtain ⟨n, hn⟩ := h
  rw [IsBadRegion, badness]
  omega

/-! ### A diagram of the three-sphere with a bad region -/

/-- The arcs of the upper circle of the diagram with three crossings. -/
def upperArcs : Set (Fin 6) := {1, 3, 5}

/-- The three regions are an octagon and two bigons. -/
theorem sideCount_threeCrossings :
    sideCount threeCrossings 0 = 8 ∧ sideCount threeCrossings 1 = 2 ∧
      sideCount threeCrossings 2 = 2 := by
  have h : ∀ f, sideCount threeCrossings f =
      (Finset.univ.filter fun d => threeCrossings.face d = f).card := fun f => by
    rw [sideCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [h, h, h]
  decide

/-- The octagon is bad and the bigons are good. -/
theorem isBadRegion_threeCrossings :
    IsBadRegion threeCrossings 0 ∧ ¬ IsBadRegion threeCrossings 1 ∧
      ¬ IsBadRegion threeCrossings 2 := by
  obtain ⟨h0, h1, h2⟩ := sideCount_threeCrossings
  simp [IsBadRegion, h0, h1, h2]

/-- The octagon has badness two and the bigons have badness zero. -/
theorem badness_threeCrossings :
    badness threeCrossings 0 = 2 ∧ badness threeCrossings 1 = 0 ∧ badness threeCrossings 2 = 0 := by
  obtain ⟨h0, h1, h2⟩ := sideCount_threeCrossings
  simp [badness, h0, h1, h2]

/-- A distance is a given positive number when it is at most that number and not at most the number
before it. -/
theorem regionDistance_eq {β : Set E} {W : Set F} {f : F} {n : ℕ}
    (h : regionDistance M β W f ≤ (n + 1 : ℕ)) (h' : ¬ regionDistance M β W f ≤ n) :
    regionDistance M β W f = (n + 1 : ℕ) := by
  refine le_antisymm h ?_
  rw [not_le] at h'
  exact_mod_cast Order.add_one_le_of_lt h'

/-- With the basepoint in the first bigon the octagon has distance one and the second bigon, which
lies beyond the octagon, has distance two. -/
theorem regionDistance_threeCrossings :
    regionDistance threeCrossings upperArcs {1} 1 = 0 ∧
      regionDistance threeCrossings upperArcs {1} 0 = 1 ∧
      regionDistance threeCrossings upperArcs {1} 2 = 2 := by
  refine ⟨(regionDistance_eq_zero_iff _).2 rfl, ?_, ?_⟩
  · refine regionDistance_eq _ (n := 0) ((regionDistance_le_iff _).2
      ⟨1, rfl, [1], le_rfl, by simp [IsCrossingChain, upperArcs, threeCrossings]⟩) ?_
    rw [Nat.cast_zero, nonpos_iff_eq_zero, regionDistance_eq_zero_iff]
    decide
  · refine regionDistance_eq _ (n := 1) ((regionDistance_le_iff _).2
      ⟨1, rfl, [1, 5], le_rfl, by simp [IsCrossingChain, upperArcs, threeCrossings]⟩) ?_
    rw [regionDistance_le_iff]
    rintro ⟨w, rfl, γ, hγ, hc⟩
    match γ, hγ, hc with
    | [], _, hc => exact absurd (show (1 : Fin 3) = 2 from hc) (by decide)
    | [d], _, ⟨_, h1, h2⟩ =>
      have h : ∀ d, threeCrossings.face d = 1 → threeCrossings.face (threeCrossings.flip d) ≠ 2 := by
        decide
      exact h d h1 h2

/-! ### Grids on the torus -/

section Grid

open CombinatorialMapB

variable (L : ℕ) [NeZero L]

/-- The regions of a grid are squares. -/
theorem sideCount_squareTorus (p : ZMod L × ZMod L) : sideCount (squareTorus L) p = 4 := by
  have e : {d // (squareTorus L).face d = p} ≃ Fin 4 :=
    { toFun := fun d => d.1.2.2
      invFun := fun j => ⟨squareTorusCorner L p j, squareTorusFace_corner L p j⟩
      left_inv := by
        rintro ⟨d, rfl⟩
        exact Subtype.ext (squareTorusCorner_face L d)
      right_inv := fun j => squareTorusCorner_snd_snd L p j }
  rw [sideCount, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- A grid has no bad region, so it is a nice diagram for every choice of basepoints. -/
theorem not_isBadRegion_squareTorus (p : ZMod L × ZMod L) : ¬ IsBadRegion (squareTorus L) p :=
  fun h => h.2 (sideCount_squareTorus L p)

/-- The vertical arcs of a grid, which make up its upper circles. -/
def verticalArcs : Set (ZMod L × ZMod L × Fin 2) := {e | e.2.2 = 1}

/-- A chain of crossed vertical arcs stays in a row, and moves in it by at most its length. -/
theorem exists_int_of_isCrossingChain : ∀ {γ : List (ZMod L × ZMod L × Fin 4)}
    {w f : ZMod L × ZMod L}, IsCrossingChain (squareTorus L) (verticalArcs L) γ w f →
      ∃ k : ℤ, |k| ≤ γ.length ∧ w = (f.1 + k, f.2)
  | [], w, f, h => ⟨0, by simp, by simpa using (show w = f from h)⟩
  | (x, y, j) :: γ, w, f, h => by
    obtain ⟨hd, rfl, hγ⟩ := h
    obtain ⟨k, hk, hf⟩ := exists_int_of_isCrossingChain hγ
    have hlen : ((((x, y, j) :: γ).length : ℕ) : ℤ) = γ.length + 1 := by simp
    fin_cases j
    · exact absurd (show (0 : Fin 2) = 1 from hd) (by decide)
    · refine ⟨k - 1, ?_, ?_⟩
      · rw [hlen]
        exact (abs_sub k 1).trans (by simpa using hk)
      · have h1 : x = f.1 + k ∧ y + 1 - 1 = f.2 := Prod.ext_iff.1 hf
        refine Prod.ext ?_ ?_
        · show x - 1 = _
          push_cast
          linear_combination h1.1
        · show y = _
          linear_combination h1.2
    · exact absurd (show (0 : Fin 2) = 1 from hd) (by decide)
    · refine ⟨k + 1, ?_, ?_⟩
      · rw [hlen]
        exact (abs_add_le k 1).trans (by simpa using hk)
      · have h1 : x - 1 = f.1 + k ∧ y - 1 = f.2 := Prod.ext_iff.1 hf
        refine Prod.ext ?_ h1.2
        show x = _
        push_cast
        linear_combination h1.1

/-- In a row of a grid `n` crossed vertical arcs lead from a region to each region at horizontal
distance `n`. -/
theorem exists_isCrossingChain (f : ZMod L × ZMod L) (n : ℕ) :
    (∃ γ : List (ZMod L × ZMod L × Fin 4), γ.length = n ∧
      IsCrossingChain (squareTorus L) (verticalArcs L) γ (f.1 + n, f.2) f) ∧
    ∃ γ : List (ZMod L × ZMod L × Fin 4), γ.length = n ∧
      IsCrossingChain (squareTorus L) (verticalArcs L) γ (f.1 - n, f.2) f := by
  induction n with
  | zero => exact ⟨⟨[], rfl, by simp [IsCrossingChain]⟩, ⟨[], rfl, by simp [IsCrossingChain]⟩⟩
  | succ n ih =>
    obtain ⟨⟨γ, hγ, hc⟩, γ', hγ', hc'⟩ := ih
    refine ⟨⟨(f.1 + (n + 1 : ℕ), f.2 + 1, 3) :: γ, by simp [hγ], rfl, ?_, ?_⟩,
      ⟨(f.1 - n, f.2, 1) :: γ', by simp [hγ'], rfl, ?_, ?_⟩⟩
    · exact Prod.ext rfl (add_sub_cancel_right f.2 1)
    · convert hc using 1
      refine Prod.ext ?_ ?_
      · show f.1 + ((n + 1 : ℕ) : ZMod L) - 1 = f.1 + n
        push_cast
        ring
      · exact add_sub_cancel_right f.2 1
    · refine Prod.ext ?_ rfl
      show f.1 - (n : ZMod L) - 1 = f.1 - ((n + 1 : ℕ) : ZMod L)
      push_cast
      ring
    · convert hc' using 1
      refine Prod.ext rfl ?_
      exact add_sub_cancel_right f.2 1

/-- In a grid whose horizontal circles are the lower and whose vertical circles are the upper ones,
the distance of a region is its horizontal distance from a basepoint in its own row. -/
theorem regionDistance_squareTorus_le_iff (W : Set (ZMod L × ZMod L)) (f : ZMod L × ZMod L)
    (n : ℕ) :
    regionDistance (squareTorus L) (verticalArcs L) W f ≤ n ↔
      ∃ k : ℤ, |k| ≤ n ∧ (f.1 + k, f.2) ∈ W := by
  rw [regionDistance_le_iff]
  constructor
  · rintro ⟨w, hw, γ, hγ, hc⟩
    obtain ⟨k, hk, rfl⟩ := exists_int_of_isCrossingChain L hc
    exact ⟨k, hk.trans (by exact_mod_cast hγ), hw⟩
  · rintro ⟨k, hk, hw⟩
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · obtain ⟨⟨γ, hγ, hc⟩, -⟩ := exists_isCrossingChain L f m
      exact ⟨_, by simpa using hw, γ, by simpa [hγ] using hk, hc⟩
    · obtain ⟨-, γ, hγ, hc⟩ := exists_isCrossingChain L f m
      exact ⟨_, by simpa [sub_eq_add_neg] using hw, γ, by simpa [hγ] using hk, hc⟩

/-- A region in a row without a basepoint is not reached. -/
theorem regionDistance_squareTorus_eq_top (W : Set (ZMod L × ZMod L)) (f : ZMod L × ZMod L)
    (h : ∀ x, (x, f.2) ∉ W) :
    regionDistance (squareTorus L) (verticalArcs L) W f = ⊤ := by
  by_contra hne
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hne
  obtain ⟨k, -, hk⟩ := (regionDistance_squareTorus_le_iff L W f n).1 hn.ge
  exact h _ hk

end Grid

end RegionDistanceTest

end Published3.Heegaard
