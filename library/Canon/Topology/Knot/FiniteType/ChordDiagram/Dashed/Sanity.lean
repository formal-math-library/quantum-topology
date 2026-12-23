import Canon.Topology.Knot.FiniteType.ChordDiagram.Dashed
import Canon.Lemmas.JacobiDiagram.BubbleChain
import Canon.Lemmas.JacobiDiagram.CircledCompletion
import Canon.Lemmas.JacobiDiagram.CircledDegree
import Canon.Lemmas.JacobiDiagram.ComponentMarking
import Canon.Lemmas.JacobiDiagram.EndsWeight
import Canon.Lemmas.JacobiDiagram.IHXTriple
import Canon.Lemmas.JacobiDiagram.SpaceForms
import Canon.Topology.ThreeManifold.HomologySphere.Vogel

noncomputable section

open JacobiDiagram (HalfEdge)
open JacobiDiagram JacobiAlgebra CircledJacobiSpace

namespace ChordDiagramDashedSanity

/-- The empty diagram. -/
def emptyDiagram (X : TangleSkeleton) (Y : Type*) : JacobiDiagram X Y where
  ends := ∅
  pair := id
  pair_pair _ := rfl
  pair_eq_self _ := by simp
  inner_mem _ _ _ h := by simp at h

/-- Relabelling the legs by the identity changes no half-edge: the place of a leg among the legs
of its label is kept.
Catalogue: qt-def-the-equivalence-relations-p-n. -/
theorem mapLabel_id {X : TangleSkeleton} {Y : Type*} (e : HalfEdge X Y) :
    HalfEdge.mapLabel id e = e := by
  rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩ <;> rfl

/-- Relabelling twice is relabelling along the composite.
Catalogue: qt-def-the-equivalence-relations-p-n. -/
theorem mapLabel_mapLabel {X : TangleSkeleton} {Y Y' Y'' : Type*} (g : Y' → Y'') (f : Y → Y')
    (e : HalfEdge X Y) :
    HalfEdge.mapLabel g (HalfEdge.mapLabel f e) = HalfEdge.mapLabel (g ∘ f) e := by
  rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩ <;> rfl

/-- Along an injection of the labels the half-edges stay distinct: the old diagram sits in the
new one, as the fixed part of `E` sits beside its free ends.
Catalogue: qt-def-the-equivalence-relations-p-n. -/
theorem mapLabel_injective {X : TangleSkeleton} {Y Y' : Type*} {f : Y → Y'}
    (hf : Function.Injective f) : Function.Injective (HalfEdge.mapLabel (X := X) f) := by
  rintro (⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩) (⟨v', k'⟩ | ⟨y', n'⟩ | ⟨j', t'⟩) h <;>
    simp_all [HalfEdge.mapLabel]
  exact hf h.1

/-- Identifying two labels identifies two legs: relabelling along a map that is not injective is
not injective.
Catalogue: qt-def-the-equivalence-relations-p-n. -/
theorem not_injective_mapLabel_const {X : TangleSkeleton} :
    ¬ Function.Injective (HalfEdge.mapLabel (X := X) fun _ : Bool => ()) := fun h =>
  absurd (HalfEdge.leg.inj (h (a₁ := .leg true 0) (a₂ := .leg false 0) rfl)).1 (by decide)

/-- The old labels, sent into `Y ⊕ Fin m`, miss the free ends: no half-edge is relabelled to a
leg with a label in `Fin m`.
Catalogue: qt-def-the-equivalence-relations-p-n. -/
theorem mapLabel_inl_ne_leg_inr {X : TangleSkeleton} {Y : Type*} {m : ℕ} (e : HalfEdge X Y)
    (i : Fin m) (k : ℕ) : HalfEdge.mapLabel Sum.inl e ≠ .leg (.inr i) k := by
  rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩ <;> simp [HalfEdge.mapLabel]

/-- Along a bijection of the labels, relabelling is the bijection `HalfEdge.mapLegs` of
half-edges.
Catalogue: qt-def-the-equivalence-relations-p-n. -/
theorem mapLabel_equiv {X : TangleSkeleton} {Y Y' : Type*} (τ : Y ≃ Y') (e : HalfEdge X Y) :
    HalfEdge.mapLabel τ e = HalfEdge.mapLegs τ e := by
  rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩ <;> rfl

/-- The exterior of `P_1` beside labels `Y`, a strut between the marked legs `0` and
`1`. -/
def strutPair {Y : Type*} : HalfEdge (.twist 0) (Y ⊕ Fin 2) → HalfEdge (.twist 0) (Y ⊕ Fin 2)
  | .leg (.inr i) 0 => .leg (.inr (if i = 0 then 1 else 0)) 0
  | e => e

theorem strutPair_marked {Y : Type*} (h : HalfEdge (.twist 0) (Y ⊕ Fin 2))
    (hh : strutPair h ≠ h) : h = .leg (.inr 0) 0 ∨ h = .leg (.inr 1) 0 := by
  rcases h with ⟨v, k⟩ | ⟨y | i, _ | n⟩ | ⟨j, t⟩
  · exact absurd rfl hh
  · exact absurd rfl hh
  · exact absurd rfl hh
  · fin_cases i <;> simp
  · exact absurd rfl hh
  · exact absurd rfl hh

theorem strutPair_strutPair {Y : Type*} (h : HalfEdge (.twist 0) (Y ⊕ Fin 2)) :
    strutPair (strutPair h) = h := by
  rcases h with ⟨v, k⟩ | ⟨y | i, _ | n⟩ | ⟨j, t⟩ <;> try rfl
  fin_cases i <;> rfl

/-- The strut between the two marked legs, with no leg labelled in `Y`. -/
def strut {Y : Type*} [DecidableEq Y] : JacobiDiagram (.twist 0) (Y ⊕ Fin 2) where
  ends := {.leg (.inr 0) 0, .leg (.inr 1) 0}
  pair := strutPair
  pair_pair := strutPair_strutPair
  pair_eq_self e := by
    rcases e with ⟨v, k⟩ | ⟨y | i, _ | n⟩ | ⟨j, t⟩
    · simp [strutPair]
    · simp [strutPair]
    · simp [strutPair]
    · fin_cases i <;> simp [strutPair]
    · simp [strutPair]
    · simp [strutPair]
  inner_mem _ _ _ h := by simp at h

/-- The two free ends of a strut, joined, close up to one trivial dashed circle and leave the
empty diagram, whatever the labels `Y` beside them.
Catalogue: qt-def-the-equivalence-relations-p-n. -/
theorem isJoin_strut {Y : Type*} : IsJoin strutPair strutPair (HalfEdge.mapLabel Sum.inl)
    (emptyDiagram (.twist 0) Y) 1 := by
  have hw : ∀ h : HalfEdge (.twist 0) (Y ⊕ Fin 2),
      @ite _ (strutPair h = h) (Classical.propDecidable _) h (strutPair (strutPair h)) = h :=
    fun h => by split_ifs <;> simp [strutPair_strutPair]
  refine ⟨?_, strutPair_strutPair, fun h hh => hh, fun h h1 h2 => absurd h2 h1,
    fun e => ⟨fun h => by simp [emptyDiagram] at h, fun h => absurd h.2 h.1⟩,
    fun e he => by simp [emptyDiagram] at he, ?_⟩
  · rintro (⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩) (⟨v', k'⟩ | ⟨y', n'⟩ | ⟨j', t'⟩) h <;>
      simp_all [HalfEdge.mapLabel]
  · symm
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b => ?_⟩, ⟨Quot.mk _ ⟨.leg (.inr 0) 0, by simp [strutPair], fun k => ?_⟩⟩⟩
    · induction a using Quot.ind with | mk a => induction b using Quot.ind with | mk b =>
      rcases strutPair_marked a.1 a.2.1 with ha | ha <;>
        rcases strutPair_marked b.1 b.2.1 with hb | hb
      · exact congrArg _ (Subtype.ext (ha.trans hb.symm))
      · exact Quot.sound (Or.inl (by rw [ha, hb]; rfl))
      · exact Quot.sound (Or.inl (by rw [ha, hb]; rfl))
      · exact congrArg _ (Subtype.ext (ha.trans hb.symm))
    · rw [Function.iterate_fixed (hw _)]; simp [strutPair]

/-- Two dashed edges, from the legs `0` and `1` of the label of `Unit` to the marked
legs `0` and `1`. -/
def twoEdgesPair : HalfEdge (.twist 0) (Unit ⊕ Fin 2) → HalfEdge (.twist 0) (Unit ⊕ Fin 2)
  | .leg (.inl _) 0 => .leg (.inr 0) 0
  | .leg (.inl _) 1 => .leg (.inr 1) 0
  | .leg (.inr i) 0 => .leg (.inl ()) i
  | e => e

/-- The two dashed edges have four ends. -/
theorem twoEdgesPair_ne {h : HalfEdge (.twist 0) (Unit ⊕ Fin 2)} (hh : twoEdgesPair h ≠ h) :
    h = .leg (.inl ()) 0 ∨ h = .leg (.inl ()) 1 ∨ h = .leg (.inr 0) 0 ∨ h = .leg (.inr 1) 0 := by
  rcases h with ⟨v, k⟩ | ⟨⟨⟩ | i, _ | _ | n⟩ | ⟨j, t⟩
  · exact absurd rfl hh
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact absurd rfl hh
  · fin_cases i <;> simp
  · exact absurd rfl hh
  · exact absurd rfl hh
  · exact absurd rfl hh

/-- Joining the two marked legs moves only these. -/
theorem legJoin_swap_ne {h : HalfEdge (.twist 0) (Unit ⊕ Fin 2)}
    (hh : legJoin (Equiv.swap 0 1) h ≠ h) : h = .leg (.inr 0) 0 ∨ h = .leg (.inr 1) 0 := by
  rcases h with ⟨v, k⟩ | ⟨⟨⟩ | i, _ | n⟩ | ⟨j, t⟩
  · exact absurd rfl hh
  · exact absurd rfl hh
  · exact absurd rfl hh
  · fin_cases i <;> simp
  · exact absurd rfl hh
  · exact absurd rfl hh

open Classical in
/-- Two dashed edges, joined at their marked ends, become one edge between the two remaining
legs: the pairing of the result follows the join, and no dashed circle appears.
Catalogue: qt-def-the-equivalence-relations-p-n. -/
theorem isJoin_twoEdges :
    IsJoin twoEdgesPair (legJoin (Equiv.swap (0 : Fin 2) 1)) (HalfEdge.mapLabel Sum.inl)
      JacobiDiagram.strut 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩) (⟨v', k'⟩ | ⟨y', n'⟩ | ⟨j', t'⟩) h <;>
      simp_all [HalfEdge.mapLabel]
  · intro h
    rcases h with ⟨v, k⟩ | ⟨⟨⟩ | i, _ | n⟩ | ⟨j, t⟩ <;> try rfl
    fin_cases i <;> simp [legJoin]
  · intro h hh
    rcases legJoin_swap_ne hh with rfl | rfl <;> simp [twoEdgesPair]
  · intro h h1 h2
    rcases twoEdgesPair_ne h1 with rfl | rfl | rfl | rfl
    · exact ⟨.leg () 0, rfl⟩
    · exact ⟨.leg () 1, rfl⟩
    · simp [legJoin] at h2
    · simp [legJoin] at h2
  · intro e
    rcases e with ⟨v, k⟩ | ⟨⟨⟩, _ | _ | n⟩ | ⟨j, t⟩ <;>
      simp [JacobiDiagram.strut, HalfEdge.mapLabel, twoEdgesPair, legJoin]
  · intro e he
    refine ⟨1, ?_⟩
    have : e = .leg () 0 ∨ e = .leg () 1 := by simpa [JacobiDiagram.strut] using he
    rcases this with rfl | rfl <;>
      simp [HalfEdge.mapLabel, twoEdgesPair, legJoin, JacobiDiagram.strut]
  · symm
    rw [Nat.card_eq_zero]
    refine Or.inl ⟨fun q => ?_⟩
    induction q using Quot.ind with | mk a =>
    obtain ⟨h, hh, hk⟩ := a
    have h1 := hk 1
    rcases legJoin_swap_ne hh with rfl | rfl <;> simp [legJoin, twoEdgesPair] at h1

/-- Following the join from the marked end `0` of the two dashed edges, one step leads
to the leg `1` of the label of `Unit`, where the walk stops. -/
theorem walk_twoEdges [inst : ∀ h : HalfEdge (.twist 0) (Unit ⊕ Fin 2),
    Decidable (legJoin (Equiv.swap (0 : Fin 2) 1) h = h)] (k : ℕ) :
    (fun h => if legJoin (Equiv.swap (0 : Fin 2) 1) h = h then h else
      twoEdgesPair (legJoin (Equiv.swap (0 : Fin 2) 1) h))^[k + 1] (.leg (.inr 0) 0) =
      .leg (.inl ()) 1 := by
  rw [Function.iterate_succ_apply, Function.iterate_fixed] <;> simp [legJoin, twoEdgesPair]

open Classical in
/-- The join of the two dashed edges is forced by the definition: the result is the one edge
between the two remaining legs, found by following the join, with no dashed circle.
Catalogue: qt-def-the-equivalence-relations-p-n. -/
theorem eq_strut_of_isJoin_twoEdges {F : JacobiDiagram (.twist 0) Unit} {c : ℕ}
    (h : IsJoin twoEdgesPair (legJoin (Equiv.swap (0 : Fin 2) 1)) (HalfEdge.mapLabel Sum.inl)
      F c) : F = JacobiDiagram.strut ∧ c = 0 := by
  obtain ⟨hν, -, -, -, hends, hwalk, hc⟩ := h
  have hmem : ∀ e, e ∈ F.ends ↔ e = .leg () 0 ∨ e = .leg () 1 := by
    intro e
    rw [hends]
    rcases e with ⟨v, k⟩ | ⟨⟨⟩, _ | _ | n⟩ | ⟨j, t⟩ <;>
      simp [HalfEdge.mapLabel, twoEdgesPair, legJoin]
  have h01 : F.pair (.leg () 0) = .leg () 1 := by
    obtain ⟨k, hk⟩ := hwalk (.leg () 0) ((hmem _).2 (Or.inl rfl))
    apply hν
    cases k with
    | zero =>
      exfalso
      generalize F.pair (.leg () 0) = e at hk
      rcases e with ⟨v, k⟩ | ⟨⟨⟩, n⟩ | ⟨j, t⟩ <;>
        simp [HalfEdge.mapLabel, twoEdgesPair] at hk
    | succ k =>
      exact hk.symm.trans (walk_twoEdges (inst := fun _ => Classical.propDecidable _) k)
  have h10 : F.pair (.leg () 1) = .leg () 0 := by rw [← h01, F.pair_pair]
  refine ⟨?_, ?_⟩
  · ext e
    · rw [hmem]; simp [JacobiDiagram.strut]
    · by_cases he : e ∈ F.ends
      · rcases (hmem e).1 he with rfl | rfl
        · rw [h01]; rfl
        · rw [h10]; rfl
      · rw [(F.pair_eq_self e).2 he]
        rw [hmem] at he
        rcases e with ⟨v, k⟩ | ⟨⟨⟩, _ | _ | n⟩ | ⟨j, t⟩ <;> simp_all [JacobiDiagram.strut]
  · rw [hc, Nat.card_eq_zero]
    refine Or.inl ⟨fun q => ?_⟩
    induction q using Quot.ind with | mk a =>
    obtain ⟨h, hh, hk⟩ := a
    have h1 := hk 1
    rcases legJoin_swap_ne hh with rfl | rfl <;> simp [legJoin, twoEdgesPair] at h1

/-- Chords `a b` and `c d` (four distinct positions) on the component `j`. -/
def chordMate (a b c d t : ℕ) : ℕ :=
  if t = a then b else if t = b then a else if t = c then d else if t = d then c else t

/-- The diagram of two chords `a b`, `c d` on the component `j`. -/
def twoChords {X : TangleSkeleton} (j : Fin X.circles ⊕ Fin X.arcs) (a b c d : ℕ)
    (h : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) : JacobiDiagram X Empty where
  ends := ({a, b, c, d} : Finset ℕ).image (HalfEdge.foot j)
  pair
    | .foot j' t => if j' = j then .foot j (chordMate a b c d t) else .foot j' t
    | e => e
  pair_pair e := by
    rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j', t⟩
    · rfl
    · exact y.elim
    · by_cases hj : j' = j
      · subst hj; simp only [if_true, HalfEdge.foot.injEq, true_and, chordMate]
        split_ifs <;> omega
      · simp [hj]
  pair_eq_self e := by
    rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j', t⟩
    · simp
    · exact y.elim
    · by_cases hj : j' = j
      · subst hj; simp only [if_true, HalfEdge.foot.injEq, true_and, chordMate, Finset.mem_image,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro h1 ⟨x, hx, hx'⟩; split_ifs at h1 <;> omega
        · intro h1; split_ifs <;> first | omega | exact absurd ⟨t, by omega, rfl⟩ h1
      · simp [hj]
  inner_mem _ _ _ h := by simp at h

/-- The partner `v ± 1` of the vertex `v` in `m` disjoint θ-graphs. -/
def thetaMate (m v : ℕ) : ℕ := if v < 2 * m then (if v % 2 = 0 then v + 1 else v - 1) else v

/-- The edges of `m` disjoint θ-graphs. -/
def thetaPair (m : ℕ) : HalfEdge (.twist 0) Empty → HalfEdge (.twist 0) Empty
  | .inner v k => .inner (thetaMate m v) k
  | e => e

theorem inner_mem_thetas_iff (m v : ℕ) (k : Fin 3) :
    HalfEdge.inner v k ∈ ((Finset.range (2 * m) ×ˢ Finset.univ).image
      fun x : ℕ × Fin 3 => (.inner x.1 x.2 : HalfEdge (.twist 0) Empty)) ↔ v < 2 * m := by
  simp

/-- `m` disjoint θ-graphs, the vertices `2i` and `2i + 1` joined slot by slot. -/
def thetas (m : ℕ) : JacobiDiagram (.twist 0) Empty where
  ends := (Finset.range (2 * m) ×ˢ Finset.univ).image fun x : ℕ × Fin 3 => .inner x.1 x.2
  pair := thetaPair m
  pair_pair e := by
    rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
    · simp only [thetaPair, HalfEdge.inner.injEq, and_true, thetaMate]; split_ifs <;> omega
    · exact y.elim
    · exact j.elim Fin.elim0 Fin.elim0
  pair_eq_self e := by
    rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
    · rw [inner_mem_thetas_iff]
      simp only [thetaPair, HalfEdge.inner.injEq, and_true, thetaMate]
      split_ifs <;> constructor <;> intro <;> omega
    · exact y.elim
    · exact j.elim Fin.elim0 Fin.elim0
  inner_mem v k k' h := by rw [inner_mem_thetas_iff] at h ⊢; exact h

theorem ends_eq_empty_iff {X : TangleSkeleton} {Y : Type*} (D : JacobiDiagram X Y) :
    D.ends = ∅ ↔ ∀ e, D.pair e = e := by
  simp only [Finset.eq_empty_iff_forall_notMem, D.pair_eq_self]

theorem ends_eq_empty_iff_of_isRelabel {X : TangleSkeleton} {Y : Type*} {σ : Equiv.Perm _}
    {D D' : JacobiDiagram X Y} (h : IsRelabel σ D D') : D.ends = ∅ ↔ D'.ends = ∅ := by
  rw [ends_eq_empty_iff, ends_eq_empty_iff]
  refine ⟨fun hD e => ?_, fun hD' e => σ.injective ?_⟩
  · rw [← σ.apply_symm_apply e, h, hD]
  · rw [← h, hD']

theorem ends_ne_empty_of_pair_ne {X : TangleSkeleton} {Y : Type*} {D : JacobiDiagram X Y}
    {e : HalfEdge X Y} (h : D.pair e ≠ e) : D.ends ≠ ∅ :=
  fun hD => h ((ends_eq_empty_iff D).1 hD e)

variable (R : Type*) [CommRing R]

open Classical in
/-- `w` on the empty diagram, `0` on the others. -/
def emptyEval {X : TangleSkeleton} {Y : Type*} (w : R) : (JacobiDiagram X Y →₀ R) →ₗ[R] R :=
  Finsupp.linearCombination R fun D => if D.ends = ∅ then w else 0

theorem emptyEval_relator {X : TangleSkeleton} {Y : Type*} (w : R) {r : JacobiDiagram X Y →₀ R}
    (hr : Relator R true r) : emptyEval R w r = 0 := by
  cases hr with
  | iso h =>
    obtain ⟨σ, hσ, -⟩ := h
    simp only [emptyEval, map_sub, Finsupp.linearCombination_single, one_smul]
    split_ifs with h1 h2 h2
    · exact sub_self w
    · exact absurd ((ends_eq_empty_iff_of_isRelabel hσ).1 h1) h2
    · exact absurd ((ends_eq_empty_iff_of_isRelabel hσ).2 h2) h1
    · exact sub_self 0
  | as _ h =>
    obtain ⟨v, hv, hσ⟩ := h
    have hD := Finset.ne_empty_of_mem hv
    have hD' := (ends_eq_empty_iff_of_isRelabel hσ).not.1 hD
    simp only [emptyEval, map_add, Finsupp.linearCombination_single, one_smul, hD, hD',
      if_false, add_zero]
  | ihx _ h =>
    obtain ⟨u, u', hu, hp, h12, h23⟩ := h
    have h1 : _ ≠ ∅ := ends_ne_empty_of_pair_ne (e := .inner u 0) (by
      rw [hp]; exact fun h => hu (HalfEdge.inner.inj h).1.symm)
    have h2 := (ends_eq_empty_iff_of_isRelabel h12).not.1 h1
    have h3 := (ends_eq_empty_iff_of_isRelabel h23).not.1 h2
    simp only [emptyEval, map_add, Finsupp.linearCombination_single, one_smul, h1, h2, h3,
      if_false, add_zero]
  | @stu S T U h =>
    obtain ⟨v, j, t, t', htt, hS, -, hTU, hT⟩ := h
    have h1 : _ ≠ ∅ := ends_ne_empty_of_pair_ne (e := .inner v 0) (by rw [hS]; simp)
    have h2 : _ ≠ ∅ := ends_ne_empty_of_pair_ne (e := .foot j t) (by
      rw [hT, if_pos rfl]
      split_ifs
      · exact fun h => by simp only [HalfEdge.foot.injEq] at h; omega
      · intro h
        have := congrArg S.pair h
        rw [S.pair_pair, ← hS, S.pair_pair] at this
        exact absurd (HalfEdge.inner.inj this).2 (by decide))
    have h3 := (ends_eq_empty_iff_of_isRelabel hTU).not.1 h2
    simp only [emptyEval, map_add, map_sub, Finsupp.linearCombination_single, one_smul, h1, h2,
      h3, if_false, sub_zero, add_zero]

open Classical in
/-- `(D, c) ↦ w c` on the empty diagram `D`, `0` on the others, on `A°(X ∪ Y)`. -/
def circledEval {X : TangleSkeleton} {Y : Type*} (w : ℕ → R) : CircledJacobiSpace R X Y →ₗ[R] R :=
  Submodule.liftQ _ (Finsupp.linearCombination R fun p : JacobiDiagram X Y × ℕ =>
      if p.1.ends = ∅ then w p.2 else 0) (Submodule.span_le.2 fun x ⟨r, c, hr, hx⟩ => by
    rw [SetLike.mem_coe, LinearMap.mem_ker, hx, Finsupp.linearCombination_mapDomain]
    exact emptyEval_relator R (w c) hr)

open Classical in
theorem circledEval_diagram {X : TangleSkeleton} {Y : Type*} (w : ℕ → R) (D : JacobiDiagram X Y)
    (c : ℕ) : circledEval R w (diagram R D c) = if D.ends = ∅ then w c else 0 := by
  simp only [circledEval, diagram, Submodule.liftQ_apply, Finsupp.linearCombination_single,
    one_smul]

/-- Renaming holds with a trivial dashed circle present: isomorphic diagrams with one circle agree.
Catalogue: qt-def-the-space-a-x-of-chord-diagrams-including-trivial-dashed-cir. -/
theorem diagram_one_eq_of_isIso {X : TangleSkeleton} {Y : Type*} {D D' : JacobiDiagram X Y}
    (h : D.IsIso D') : diagram R D 1 = diagram R D' 1 := by
  refine (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨_, 1, .iso h, ?_⟩)
  rw [Finsupp.mapDomain_sub, Finsupp.mapDomain_single, Finsupp.mapDomain_single]

/-- Trivial dashed circles have degree `0`: `D` with `c` circles lies in the degree of `D`.
Catalogue: qt-def-the-space-a-x-of-chord-diagrams-including-trivial-dashed-cir. -/
theorem diagram_mem_gradedPart {X : TangleSkeleton} {Y : Type*} (D : JacobiDiagram X Y) (c : ℕ) :
    diagram R D c ∈ gradedPart R X Y D.degree :=
  Submodule.subset_span ⟨D, c, rfl, rfl⟩

/-- The circle count is not collapsed: the empty diagram with `0` and with `1` trivial dashed
circle differ (over any nontrivial `R`).
Catalogue: qt-def-the-space-a-x-of-chord-diagrams-including-trivial-dashed-cir. -/
theorem diagram_zero_ne_diagram_one [Nontrivial R] {X : TangleSkeleton} {Y : Type*} :
    diagram R (emptyDiagram X Y) 0 ≠ diagram R (emptyDiagram X Y) 1 := by
  intro h
  have := congrArg (circledEval R fun c => if c = 1 then 1 else 0) h
  simp [circledEval_diagram, emptyDiagram] at this

/-- The empty diagram has no vertex, so its degree is `0`. -/
theorem degree_emptyDiagram (X : TangleSkeleton) (Y : Type*) : (emptyDiagram X Y).degree = 0 := by
  simp [JacobiDiagram.degree, emptyDiagram]

/-- The empty diagram has degree `0`, so with any number of trivial dashed circles it lies in the
part of degree `0`: a trivial dashed circle has no vertex. -/
theorem diagram_emptyDiagram_mem_gradedPart_zero {X : TangleSkeleton} {Y : Type*} (c : ℕ) :
    diagram R (emptyDiagram X Y) c ∈ gradedPart R X Y 0 :=
  (CircledJacobiSpace.diagram_mem_gradedPart_iff 0 _ c).2 (Or.inl (degree_emptyDiagram X Y))

/-- The circles do not raise the degree: the empty diagram with `c` trivial dashed circles lies
in no part of positive degree (over any nontrivial `R`). -/
theorem diagram_emptyDiagram_notMem_gradedPart [Nontrivial R] {X : TangleSkeleton} {Y : Type*}
    (c : ℕ) {n : ℕ} (hn : n ≠ 0) : diagram R (emptyDiagram X Y) c ∉ gradedPart R X Y n := by
  intro h
  rcases (CircledJacobiSpace.diagram_mem_gradedPart_iff n _ c).1 h with h | h
  · exact hn (h.symm.trans (degree_emptyDiagram X Y))
  · have := congrArg (circledEval R fun _ => 1) h
    simp [circledEval_diagram, emptyDiagram] at this

/-- A strut has two univalent vertices and no other, so its degree is `1`: with any number of
trivial dashed circles it lies in the part of degree `1`. -/
theorem diagram_strut_mem_gradedPart_one (c : ℕ) :
    diagram R (strut (Y := Empty)) c ∈ gradedPart R (.twist 0) (Empty ⊕ Fin 2) 1 :=
  CircledJacobiSpace.diagram_mem_gradedPart (strut (Y := Empty)) c

/-- A strut with any number of trivial dashed circles does not lie in the part of degree `0`
(over any nontrivial `R`). -/
theorem diagram_strut_notMem_gradedPart_zero [Nontrivial R] (c : ℕ) :
    diagram R (strut (Y := Empty)) c ∉ gradedPart R (.twist 0) (Empty ⊕ Fin 2) 0 := by
  intro h
  rcases (CircledJacobiSpace.diagram_mem_gradedPart_iff 0 _ c).1 h with h | h
  · exact absurd h (by decide)
  · refine CircledJacobiSpace.diagram_ne_zero (fun h0 => ?_) c h
    have h1 := congrArg (JacobiSpace.strutFunctional R (.twist 0) (Empty ⊕ Fin 2) 2) h0
    rw [JacobiSpace.strutFunctional_mk, strutWeight_of_isStruts ⟨by decide, by decide⟩,
      map_zero, Int.cast_one] at h1
    exact one_ne_zero h1

/-- The tripod, one trivalent vertex whose three half-edges end in legs labelled `0`,
`1`, `2`, in this cyclic order. -/
def tripod : JacobiDiagram (.twist 0) (Fin 3) := caterpillar (n := 1) id

/-- The tripod has the three half-edges of one trivalent vertex and three legs. -/
theorem ends_tripod : tripod.ends =
    {.inner 0 0, .inner 0 1, .inner 0 2, .leg 0 0, .leg 1 1, .leg 2 2} := by
  simp only [tripod, caterpillar]
  decide

/-- The tripod has one trivalent and three univalent vertices, so its degree is `2`. -/
theorem degree_tripod : tripod.degree = 2 := by
  rw [JacobiDiagram.degree, ends_tripod]
  decide

/-- The class of the tripod in the space of Jacobi diagrams is not zero. -/
theorem mk_tripod_ne_zero [Nontrivial R] :
    (Submodule.Quotient.mk (Finsupp.single tripod 1) : JacobiSpace R (.twist 0) (Fin 3)) ≠ 0 := by
  intro h0
  have h1 := congrArg (JacobiSpace.tripodFunctional R) h0
  have hv : tripod.HasOnlyVertex 0 := fun w k => by
    rw [ends_tripod]
    simp only [Finset.mem_insert, Finset.mem_singleton, HalfEdge.inner.injEq, reduceCtorEq,
      or_false]
    constructor
    · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩) <;> exact h
    · rintro rfl
      fin_cases k <;> simp
  rw [JacobiSpace.tripodFunctional_mk, tripodSign_of_hasOnlyVertex hv, map_zero] at h1
  have h2 : tripod.vertexSign 0 = 1 := by
    simp [vertexSign, tripod, caterpillar, caterpillarPair, HalfEdge.colour?, cyclicSign]
  rw [h2, Int.cast_one] at h1
  exact one_ne_zero h1

/-- A trivalent vertex counts once in the degree: the tripod (one trivalent vertex, three legs)
with any number of trivial dashed circles lies in the part of degree `2`. -/
theorem diagram_tripod_mem_gradedPart_two (c : ℕ) :
    diagram R tripod c ∈ gradedPart R (.twist 0) (Fin 3) 2 :=
  (CircledJacobiSpace.diagram_mem_gradedPart_iff 2 _ c).2 (Or.inl degree_tripod)

/-- The tripod with any number of trivial dashed circles lies in no part of another degree (over
any nontrivial `R`): not in degree `1`, as if only its legs counted, nor in degree `3`, as if
each of the three half-edges at its trivalent vertex counted. -/
theorem diagram_tripod_notMem_gradedPart [Nontrivial R] (c : ℕ) {n : ℕ} (hn : n ≠ 2) :
    diagram R tripod c ∉ gradedPart R (.twist 0) (Fin 3) n := by
  intro h
  rcases (CircledJacobiSpace.diagram_mem_gradedPart_iff n _ c).1 h with h | h
  · exact hn (h.symm.trans degree_tripod)
  · exact CircledJacobiSpace.diagram_ne_zero (mk_tripod_ne_zero R) c h

/-- The relations of `A°(X ∪ Y)` are homogeneous for the degree: taking the part of degree `n`
of a combination of diagrams with circles is well defined on the space, and it is a projection
onto the part of degree `n`. -/
theorem exists_degreeProjection {X : TangleSkeleton} {Y : Type*} (n : ℕ) :
    ∃ p : CircledJacobiSpace R X Y →ₗ[R] CircledJacobiSpace R X Y,
      (∀ D c, p (diagram R D c) = if D.degree = n then diagram R D c else 0) ∧
        LinearMap.range p = gradedPart R X Y n ∧ ∀ x ∈ gradedPart R X Y n, p x = x :=
  ⟨CircledJacobiSpace.degreeProjection R X Y n, CircledJacobiSpace.degreeProjection_diagram n,
    le_antisymm (by rintro _ ⟨x, rfl⟩; exact CircledJacobiSpace.degreeProjection_mem n x)
      fun x hx => ⟨x, CircledJacobiSpace.degreeProjection_of_mem_self hx⟩,
    fun _ hx => CircledJacobiSpace.degreeProjection_of_mem_self hx⟩

/-- `A°(X ∪ Y)` is graded by the degree: it is the internal direct sum of its parts.
-/
theorem isInternal_gradedPart {X : TangleSkeleton} {Y : Type*} :
    DirectSum.IsInternal (gradedPart R X Y) :=
  CircledJacobiSpace.isInternal_gradedPart R X Y

/-- A diagram with `c` trivial dashed circles lies in the part of degree `n` exactly when the
diagram has degree `n`, whatever `c`, or is zero in the space. -/
theorem diagram_mem_gradedPart_iff {X : TangleSkeleton} {Y : Type*} (n : ℕ)
    (D : JacobiDiagram X Y) (c : ℕ) :
    diagram R D c ∈ gradedPart R X Y n ↔ D.degree = n ∨ diagram R D c = 0 :=
  CircledJacobiSpace.diagram_mem_gradedPart_iff n D c

/-! ### The completion `Â°(X ∪ Y)` -/

/-- The completion starts in degree `0`: the empty diagram without circles, the unit of `A°(∅)`,
is the component of degree `0` of one of its elements. -/
theorem completion_exists_apply_zero_eq_empty :
    ∃ x : CircledJacobiSpace.Completion ℚ (.twist 0) Empty,
      (x 0 : CircledJacobiSpace ℚ (.twist 0) Empty) =
        diagram ℚ (emptyDiagram (.twist 0) Empty) 0 :=
  ⟨Pi.single 0 ⟨_, diagram_emptyDiagram_mem_gradedPart_zero ℚ 0⟩, by rw [Pi.single_eq_same]⟩

/-- The components are indexed by the degree, and a trivial dashed circle has degree `0`: the
component of degree `1` of an element of the completion is never the empty diagram with `c`
trivial dashed circles. -/
theorem completion_apply_one_ne_empty (x : CircledJacobiSpace.Completion ℚ (.twist 0) Empty)
    (c : ℕ) : (x 1 : CircledJacobiSpace ℚ (.twist 0) Empty) ≠
      diagram ℚ (emptyDiagram (.twist 0) Empty) c := fun h =>
  diagram_emptyDiagram_notMem_gradedPart ℚ c one_ne_zero (h ▸ (x 1).2)

/-- Exactly one linear map from `A°(X ∪ Y)` to its completion sends every diagram with its
trivial dashed circles to the series that has it in the degree of the diagram and zero in the
other degrees. -/
theorem completion_embedding_existsUnique (X : TangleSkeleton) (Y : Type*) :
    ∃! ι : CircledJacobiSpace R X Y →ₗ[R] CircledJacobiSpace.Completion R X Y,
      ∀ (D : JacobiDiagram X Y) (c n : ℕ), (ι (diagram R D c) n : CircledJacobiSpace R X Y) =
        if D.degree = n then diagram R D c else 0 := by
  refine ⟨CircledJacobiSpace.toCompletion R X Y,
    fun D c n => CircledJacobiSpace.degreeProjection_diagram n D c, fun ι hι => ?_⟩
  refine LinearMap.ext fun x => ?_
  induction x using CircledJacobiSpace.induction_on with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | smul a x hx => rw [map_smul, map_smul, hx]
  | diagram D c =>
    funext n
    exact Subtype.ext ((hι D c n).trans (CircledJacobiSpace.degreeProjection_diagram n D c).symm)

/-- `A°(X ∪ Y)` lies in its completion: this map is injective. -/
theorem completion_embedding_injective (X : TangleSkeleton) (Y : Type*)
    (ι : CircledJacobiSpace R X Y →ₗ[R] CircledJacobiSpace.Completion R X Y)
    (hι : ∀ (D : JacobiDiagram X Y) (c n : ℕ), (ι (diagram R D c) n : CircledJacobiSpace R X Y) =
      if D.degree = n then diagram R D c else 0) : Function.Injective ι := by
  obtain rfl : ι = CircledJacobiSpace.toCompletion R X Y :=
    (completion_embedding_existsUnique R X Y).unique hι
      fun D c n => CircledJacobiSpace.degreeProjection_diagram n D c
  exact CircledJacobiSpace.toCompletion_injective

/-- The image of `A°(X ∪ Y)` in its completion is made of the series with finitely many
components that are not zero. -/
theorem completion_mem_range_embedding_iff (X : TangleSkeleton) (Y : Type*)
    (ι : CircledJacobiSpace R X Y →ₗ[R] CircledJacobiSpace.Completion R X Y)
    (hι : ∀ (D : JacobiDiagram X Y) (c n : ℕ), (ι (diagram R D c) n : CircledJacobiSpace R X Y) =
      if D.degree = n then diagram R D c else 0) (x : CircledJacobiSpace.Completion R X Y) :
    x ∈ LinearMap.range ι ↔ {n : ℕ | (x n : CircledJacobiSpace R X Y) ≠ 0}.Finite := by
  obtain rfl : ι = CircledJacobiSpace.toCompletion R X Y :=
    (completion_embedding_existsUnique R X Y).unique hι
      fun D c n => CircledJacobiSpace.degreeProjection_diagram n D c
  constructor
  · rintro ⟨y, rfl⟩
    exact CircledJacobiSpace.finite_setOf_toCompletion_ne_zero y
  · intro hx
    refine ⟨∑ m ∈ hx.toFinset, (x m : CircledJacobiSpace R X Y), ?_⟩
    funext n
    refine Subtype.ext ?_
    rw [CircledJacobiSpace.toCompletion_apply, map_sum,
      Finset.sum_congr rfl fun m _ => CircledJacobiSpace.degreeProjection_of_mem (x m).2 n,
      Finset.sum_ite_eq']
    split_ifs with hn
    · rfl
    · by_contra h
      exact hn (hx.mem_toFinset.2 fun h0 => h h0.symm)

/-- The completion holds formal infinite sums, already for chord diagrams on one circle: the
series of the diagrams of `n` chords side by side, one in each degree, has no zero component. -/
theorem completion_exists_forall_ne_zero :
    ∃ x : CircledJacobiSpace.Completion ℚ (.ofLink 1) Empty,
      ∀ n, (x n : CircledJacobiSpace ℚ (.ofLink 1) Empty) ≠ 0 :=
  ⟨fun n => ⟨_, CircledJacobiSpace.diagram_chordUnion_mem_gradedPart (.inl ⟨0, Nat.one_pos⟩) n 0⟩,
    fun n => CircledJacobiSpace.diagram_chordUnion_ne_zero (.inl ⟨0, Nat.one_pos⟩) n 0⟩

/-- The completion is bigger than `A°(X)`: on one circle the embedding does not reach the series
of the diagrams of `n` chords side by side. -/
theorem completion_embedding_not_surjective
    (ι : CircledJacobiSpace ℚ (.ofLink 1) Empty →ₗ[ℚ]
      CircledJacobiSpace.Completion ℚ (.ofLink 1) Empty)
    (hι : ∀ (D : JacobiDiagram (.ofLink 1) Empty) (c n : ℕ),
      (ι (diagram ℚ D c) n : CircledJacobiSpace ℚ (.ofLink 1) Empty) =
        if D.degree = n then diagram ℚ D c else 0) : ¬ Function.Surjective ι := by
  intro hs
  obtain ⟨x, hx⟩ := completion_exists_forall_ne_zero
  obtain ⟨y, hy⟩ := hs x
  have hfin := (completion_mem_range_embedding_iff ℚ (.ofLink 1) Empty ι hι x).1 ⟨y, hy⟩
  exact Set.infinite_univ (hfin.subset fun n _ => hx n)

/-- On one circle the completion is uncountable: every set of degrees is the set of the degrees
in which one of its elements has a component that is not zero. -/
theorem completion_uncountable :
    Uncountable (CircledJacobiSpace.Completion ℚ (.ofLink 1) Empty) := by
  classical
  obtain ⟨x, hx⟩ := completion_exists_forall_ne_zero
  refine ⟨fun hc => ?_⟩
  obtain ⟨f, hf⟩ := hc
  refine Function.cantor_injective (fun s : Set ℕ => f fun n => if n ∈ s then x n else 0)
    fun s t hst => Set.ext fun n => ?_
  have h := congrFun (hf hst) n
  by_cases hs : n ∈ s <;> by_cases ht : n ∈ t <;> simp only [hs, ht, if_true, if_false] at h
  · exact iff_of_true hs ht
  · exact absurd (congrArg Subtype.val h) (hx n)
  · exact absurd (congrArg Subtype.val h).symm (hx n)
  · exact iff_of_false hs ht

/-- The completion is taken as for the space of diagrams without trivial dashed circles:
forgetting the circles, degree by degree, is a linear map from `Â°(X ∪ Y)` onto the completion
of that space. -/
theorem completion_exists_surjective_forget (X : TangleSkeleton) (Y : Type*) :
    ∃ π : CircledJacobiSpace.Completion R X Y →ₗ[R] JacobiSpace.Completion R X Y,
      Function.Surjective π ∧ ∀ (x : CircledJacobiSpace.Completion R X Y)
        (D : JacobiDiagram X Y) (c n : ℕ), (x n : CircledJacobiSpace R X Y) = diagram R D c →
          (π x n : JacobiSpace R X Y) = Submodule.Quotient.mk (.single D 1) := by
  refine ⟨LinearMap.pi fun n => ((CircledJacobiSpace.forgetCircles R X Y).restrict
    fun x hx => CircledJacobiSpace.forgetCircles_mem_gradedPart hx) ∘ₗ LinearMap.proj n,
    fun y => ⟨fun n => ⟨CircledJacobiSpace.withCircles R X Y 0 (y n),
      CircledJacobiSpace.withCircles_mem_gradedPart 0 (y n).2⟩, ?_⟩, fun x D c n h => ?_⟩
  · funext n
    exact Subtype.ext (CircledJacobiSpace.forgetCircles_withCircles 0 (y n : JacobiSpace R X Y))
  · exact (congrArg (CircledJacobiSpace.forgetCircles R X Y) h).trans
      (CircledJacobiSpace.forgetCircles_diagram D c)

/-- The relations of `A(X ∪ Y)` hold in `A°(X ∪ Y)` beside any number of trivial dashed circles:
the antisymmetry, IHX and STU combinations vanish. -/
theorem diagram_relations {X : TangleSkeleton} {Y : Type*} (c : ℕ) :
    (∀ D D' : JacobiDiagram X Y, IsAS D D' → diagram R D c + diagram R D' c = 0) ∧
    (∀ D₁ D₂ D₃ : JacobiDiagram X Y, IsIHX D₁ D₂ D₃ →
      diagram R D₁ c + diagram R D₂ c + diagram R D₃ c = 0) ∧
    ∀ S T U : JacobiDiagram X Y, IsSTU S T U →
      diagram R S c - diagram R T c + diagram R U c = 0 := by
  have key : ∀ {r : JacobiDiagram X Y →₀ R}, Relator R true r →
      CircledJacobiSpace.withCircles R X Y c (Submodule.Quotient.mk r) = 0 := fun hr => by
    rw [(Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span hr), map_zero]
  refine ⟨fun D D' h => ?_, fun D₁ D₂ D₃ h => ?_, fun S T U h => ?_⟩
  · simpa [CircledJacobiSpace.withCircles_mk] using key (Relator.as rfl h)
  · simpa [CircledJacobiSpace.withCircles_mk] using key (Relator.ihx rfl h)
  · simpa [CircledJacobiSpace.withCircles_mk] using key (Relator.stu h)

/-- Value: two diagrams on four legs that differ in the orientation of one vertex add up to zero,
beside any number of trivial dashed circles. -/
theorem diagram_ihxY_add_ihxZ (c : ℕ) :
    diagram R ihxY c + diagram R ihxZ c = 0 :=
  (diagram_relations R c).1 _ _ isAS_ihxY_ihxZ

/-- The space `A°(X ∪ Y)` is a copy of `A(X ∪ Y)` for every number of trivial dashed circles and
nothing else: the direct sum of these copies is isomorphic to it, the class of `D` in the copy
`c` going to `D` beside `c` circles. -/
theorem exists_linearEquiv_copies {X : TangleSkeleton} {Y : Type*} :
    ∃ e : (ℕ →₀ JacobiSpace R X Y) ≃ₗ[R] CircledJacobiSpace R X Y,
      ∀ (D : JacobiDiagram X Y) (c : ℕ),
        e (.single c (Submodule.Quotient.mk (.single D 1))) = diagram R D c := by
  let back : (JacobiDiagram X Y × ℕ →₀ R) →ₗ[R] ℕ →₀ JacobiSpace R X Y :=
    Finsupp.linearCombination R fun p => .single p.2 (Submodule.Quotient.mk (.single p.1 1))
  have hback : Submodule.span R {x : JacobiDiagram X Y × ℕ →₀ R | ∃ r c,
      Relator R true r ∧ x = r.mapDomain (·, c)} ≤ back.ker := Submodule.span_le.2 (by
    rintro _ ⟨r, c, hr, rfl⟩
    have h2 : back (r.mapDomain (·, c)) = Finsupp.lsingle (R := R) c (Submodule.Quotient.mk r) := by
      clear hr
      induction r using Finsupp.induction_linear with
      | zero => simp
      | add f g hf hg =>
        rw [Finsupp.mapDomain_add, map_add, hf, hg, Submodule.Quotient.mk_add, map_add]
      | single D a =>
        rw [Finsupp.mapDomain_single, Finsupp.linearCombination_single,
          Finsupp.lsingle_apply, Finsupp.smul_single, ← Submodule.Quotient.mk_smul,
          Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [SetLike.mem_coe, LinearMap.mem_ker, h2, (Submodule.Quotient.mk_eq_zero _).2
      (Submodule.subset_span hr), map_zero])
  refine ⟨LinearEquiv.ofLinearMap (Finsupp.lsum R fun c => CircledJacobiSpace.withCircles R X Y c)
    (Submodule.liftQ _ back hback) ?_ ?_, fun D c => ?_⟩
  · refine Submodule.linearMap_qext _ (Finsupp.lhom_ext fun p a => ?_)
    rw [← mul_one a, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul]
    congr 1
    simp [back, CircledJacobiSpace.withCircles_mk, diagram]
  · refine Finsupp.lhom_ext fun c x => ?_
    induction x using Submodule.Quotient.induction_on with
    | H f =>
      induction f using Finsupp.induction_linear with
      | zero => simp
      | add f g hf hg =>
        rw [Submodule.Quotient.mk_add, Finsupp.single_add, map_add, map_add, hf, hg]
      | single D a =>
        rw [← mul_one a, ← smul_eq_mul, ← Finsupp.smul_single, Submodule.Quotient.mk_smul,
          ← Finsupp.smul_single, map_smul, map_smul]
        congr 1
        simp [back, CircledJacobiSpace.withCircles_mk, diagram]
  · simp [CircledJacobiSpace.withCircles_mk]

/-- `P_1` kills the empty diagram with `c + 1` trivial dashed circles (a strut with its two
ends joined, beside `c` circles), whatever the labels `Y`. -/
theorem circles_mem_pairingRelation_one {Y : Type*} (c : ℕ) :
    diagram R (emptyDiagram (.twist 0) Y) (c + 1) ∈ pairingRelation R (.twist 0) Y 1 := by
  classical
  have key : ∀ i x : Fin 2, x ≠ i → x = if i = 0 then 1 else 0 := by decide
  have hcard : (Finset.univ.filter fun π : Equiv.Perm (Fin (2 * 1)) =>
      ∀ i, π (π i) = i ∧ π i ≠ i).card = 1 := by decide
  refine Submodule.subset_span ⟨strut, fun _ => emptyDiagram _ _, fun _ => 1, c, ?_, ?_, ?_⟩
  · intro i k; fin_cases i <;> cases k <;> simp [strut]
  · intro π hπ
    have hj : legJoin π = strutPair (Y := Y) := by
      funext h
      rcases h with ⟨v, k⟩ | ⟨y | i, _ | n⟩ | ⟨j, t⟩ <;> try rfl
      exact congrArg (fun x => HalfEdge.leg (Sum.inr x) 0) (key i (π i) (hπ i).2)
    rw [hj]
    exact isJoin_strut
  · rw [Finset.sum_const, hcard, one_smul, add_comm]

/-- `P_1` kills a lone trivial dashed circle (the strut with its two ends joined).
Catalogue: qt-def-the-equivalence-relations-p-n. -/
theorem circle_mem_pairingRelation_one :
    diagram R (emptyDiagram (.twist 0) Empty) 1 ∈ pairingRelation R (.twist 0) Empty 1 :=
  circles_mem_pairingRelation_one R 0

/-- `P_1` applies beside other trivial dashed circles: it kills two of them.
Catalogue: qt-def-the-equivalence-relations-p-n. -/
theorem two_circles_mem_pairingRelation_one :
    diagram R (emptyDiagram (.twist 0) Empty) 2 ∈ pairingRelation R (.twist 0) Empty 1 :=
  circles_mem_pairingRelation_one R 1

/-- `P_0` kills every diagram: the sum over the single empty pairing is `D` with its circles.
Catalogue: qt-def-the-equivalence-relations-p-n. -/
theorem diagram_mem_pairingRelation_zero {X : TangleSkeleton} {Y : Type*} (D : JacobiDiagram X Y)
    (c : ℕ) : diagram R D c ∈ pairingRelation R X Y 0 := by
  have hcard : (Finset.univ.filter fun π : Equiv.Perm (Fin (2 * 0)) =>
      ∀ i, π (π i) = i ∧ π i ≠ i).card = 1 := by decide
  have hν : ∀ e : HalfEdge X Y, HalfEdge.mapLabel (Sum.inl (β := Fin (2 * 0))) e =
      HalfEdge.mapLegs (Equiv.sumEmpty Y (Fin 0)).symm e := by
    rintro (⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩) <;> rfl
  have hj : ∀ (π : Equiv.Perm (Fin (2 * 0))) (h : HalfEdge X (Y ⊕ Fin (2 * 0))),
      legJoin π h = h := by
    intro π h
    rcases h with ⟨v, k⟩ | ⟨y | i, _ | n⟩ | ⟨j, t⟩ <;> first | rfl | exact i.elim0
  refine Submodule.subset_span ⟨D.mapLegs (Equiv.sumEmpty Y (Fin 0)).symm, fun _ => D,
    fun _ => 0, c, fun i => i.elim0, fun π _ => ?_, ?_⟩
  · refine ⟨fun a b hab => ?_, fun h => by rw [hj, hj], fun h hh => absurd (hj π h) hh,
      fun h _ _ => ⟨(HalfEdge.mapLegs (Equiv.sumEmpty Y (Fin 0)).symm).symm h, ?_⟩,
      fun e => ?_, fun e _ => ⟨0, ?_⟩, ?_⟩
    · rw [hν, hν] at hab
      exact (HalfEdge.mapLegs _).injective hab
    · rw [hν, Equiv.apply_symm_apply]
    · rw [hj, hν]
      simp [JacobiDiagram.mapLegs, D.pair_eq_self]
    · show (D.mapLegs _).pair (HalfEdge.mapLabel Sum.inl e) = HalfEdge.mapLabel Sum.inl (D.pair e)
      rw [hν, hν]
      simp [JacobiDiagram.mapLegs]
    · rw [eq_comm, Nat.card_eq_zero]
      exact Or.inl ⟨fun q => Quot.ind (β := fun _ => False) (fun a => a.2.1 (hj π a.1)) q⟩
  · rw [Finset.sum_const, hcard, one_smul, zero_add]

/-- `P_0` is `⊤`: the classes `(D, c)`, all in `P_0`, span `A°(X ∪ Y)`.
Catalogue: qt-def-the-equivalence-relations-p-n. -/
theorem pairingRelation_zero_eq_top {X : TangleSkeleton} {Y : Type*} :
    pairingRelation R X Y 0 = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  induction x using Submodule.Quotient.induction_on with | H f => ?_
  induction f using Finsupp.induction_linear with
  | zero => rw [Submodule.Quotient.mk_zero]; exact Submodule.zero_mem _
  | add f g hf hg => rw [Submodule.Quotient.mk_add]; exact Submodule.add_mem _ hf hg
  | single p r =>
    rw [← Finsupp.smul_single_one, Submodule.Quotient.mk_smul]
    exact Submodule.smul_mem _ r (diagram_mem_pairingRelation_zero R p.1 p.2)

/-- `P_n` on `Â°(X ∪ Y)` is read degree by degree: `x` lies in it iff every `x d` lies in `P_n`.
Catalogue: qt-def-the-equivalence-relations-p-n. -/
theorem mem_completedPairingRelation_iff {X : TangleSkeleton} {Y : Type*} (n : ℕ)
    (x : CircledJacobiSpace.Completion R X Y) : x ∈ completedPairingRelation R X Y n ↔
      ∀ d, (x d : CircledJacobiSpace R X Y) ∈ pairingRelation R X Y n :=
  ⟨fun h d => h d (Set.mem_univ d), fun h d _ => h d⟩

/-- `P_1` on `Â°(∅)` holds a non-zero element: a lone trivial dashed circle in its degree.
Catalogue: qt-def-the-equivalence-relations-p-n. -/
theorem exists_ne_zero_mem_completedPairingRelation :
    ∃ x : CircledJacobiSpace.Completion ℚ (.twist 0) Empty, x ≠ 0 ∧
      x ∈ CircledJacobiSpace.completedPairingRelation ℚ (.twist 0) Empty 1 := by
  refine ⟨Pi.single (emptyDiagram (.twist 0) Empty).degree
    ⟨diagram ℚ (emptyDiagram (.twist 0) Empty) 1, diagram_mem_gradedPart ℚ _ 1⟩, fun h => ?_,
    fun d _ => ?_⟩
  · have h1 := congrArg (fun x : CircledJacobiSpace.Completion ℚ (.twist 0) Empty =>
      (x (emptyDiagram (.twist 0) Empty).degree : CircledJacobiSpace ℚ (.twist 0) Empty)) h
    simp only [Pi.single_eq_same, Pi.zero_apply, ZeroMemClass.coe_zero] at h1
    have h2 := congrArg (circledEval ℚ fun c => if c = 1 then 1 else 0) h1
    simp [circledEval_diagram, emptyDiagram] at h2
  · by_cases hd : d = (emptyDiagram (.twist 0) Empty).degree
    · subst hd
      rw [Pi.single_eq_same]
      exact circle_mem_pairingRelation_one ℚ
    · rw [Pi.single_eq_of_ne hd]
      exact Submodule.zero_mem _

/-- `P_1` on `Â°` beside a label that no leg carries: the lone trivial dashed circle, in its
degree, is killed there too, since the strut behind it has no labelled leg.
Catalogue: qt-def-the-equivalence-relations-p-n. -/
theorem exists_circle_mem_completedPairingRelation_unit :
    ∃ x : CircledJacobiSpace.Completion ℚ (.twist 0) Unit,
      (x (emptyDiagram (.twist 0) Unit).degree : CircledJacobiSpace ℚ (.twist 0) Unit) =
        diagram ℚ (emptyDiagram (.twist 0) Unit) 1 ∧
      x ∈ CircledJacobiSpace.completedPairingRelation ℚ (.twist 0) Unit 1 := by
  refine ⟨Pi.single (emptyDiagram (.twist 0) Unit).degree
    ⟨diagram ℚ (emptyDiagram (.twist 0) Unit) 1, diagram_mem_gradedPart ℚ _ 1⟩, ?_,
    fun d _ => ?_⟩
  · rw [Pi.single_eq_same]
  · by_cases hd : d = (emptyDiagram (.twist 0) Unit).degree
    · subst hd
      rw [Pi.single_eq_same]
      exact circles_mem_pairingRelation_one ℚ 0
    · rw [Pi.single_eq_of_ne hd]
      exact Submodule.zero_mem _

open Classical in
/-- A join of finitely many ends of an involutive exterior that leaves no ends closes a
loop through every joined end, so it counts at least one trivial dashed circle. -/
theorem isJoin_pos_of_ends_eq_empty {X : TangleSkeleton} {Y : Type*} {H : Type*} {p j : H → H}
    {ν : HalfEdge X Y → H} {F : JacobiDiagram X Y} {c : ℕ} (hJ : IsJoin p j ν F c)
    (hp : ∀ h, p (p h) = h) (hfin : Finite {h // j h ≠ h}) (h0 : H) (hh0 : j h0 ≠ h0)
    (hF : F.ends = ∅) : 0 < c := by
  obtain ⟨-, hjj, hjp, hsurj, hends, -, hc⟩ := hJ
  have step : ∀ h, j h ≠ h →
      j (if j h = h then h else p (j h)) ≠ (if j h = h then h else p (j h)) := by
    intro h hh
    rw [if_neg hh]
    intro hg
    have h2 := hjp (j h) (by rw [hjj]; exact fun e => hh e.symm)
    obtain ⟨e, he⟩ := hsurj (p (j h)) (by rw [hp]; exact fun e => h2 e.symm) hg
    have he' := (hends e).2 ⟨by rw [he, hp]; exact fun e => h2 e.symm, by rw [he]; exact hg⟩
    rw [hF] at he'
    exact Finset.notMem_empty _ he'
  have hall : ∀ k, j ((fun h => if j h = h then h else p (j h))^[k] h0) ≠
      (fun h => if j h = h then h else p (j h))^[k] h0 := by
    intro k
    induction k with
    | zero => exact hh0
    | succ k ih => rw [Function.iterate_succ_apply']; exact step _ ih
  have : Finite {h // j h ≠ h ∧ ∀ k, j ((fun h => if j h = h then h else p (j h))^[k] h) ≠
      (fun h => if j h = h then h else p (j h))^[k] h} :=
    Finite.of_injective (fun x => (⟨x.1, x.2.1⟩ : {h // j h ≠ h}))
      (fun a b hab => Subtype.ext (Subtype.mk.inj hab))
  rw [hc]
  exact Nat.card_pos_iff.2 ⟨⟨Quot.mk _ ⟨h0, hh0, hall⟩⟩, inferInstance⟩

/-- `legJoin π` moves only the marked legs `.leg (inr i) 0`. -/
theorem finite_legJoin_ne {X : TangleSkeleton} {Y : Type*} {m : ℕ} (π : Equiv.Perm (Fin m)) :
    Finite {h : HalfEdge X (Y ⊕ Fin m) // legJoin π h ≠ h} := by
  refine Set.Finite.to_subtype ((Set.finite_range fun i : Fin m =>
    (HalfEdge.leg (.inr i) 0 : HalfEdge X (Y ⊕ Fin m))).subset fun h hh => ?_)
  rcases h with ⟨v, k⟩ | ⟨y | i, _ | n⟩ | ⟨j, t⟩
  · exact absurd rfl hh
  · exact absurd rfl hh
  · exact absurd rfl hh
  · exact ⟨i, rfl⟩
  · exact absurd rfl hh
  · exact absurd rfl hh

/-- For `n ≥ 1`, `P_n` lies in the kernel of `(D, c) ↦ [D = ∅ ∧ c = 0]`. -/
theorem pairingRelation_le_ker {X : TangleSkeleton} {Y : Type*} {n : ℕ} (hn : 0 < n) :
    pairingRelation R X Y n ≤ LinearMap.ker (circledEval R fun c => if c = 0 then 1 else 0) := by
  refine Submodule.span_le.2 ?_
  rintro x ⟨E, F, c, c₀, -, hJ, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_sum]
  refine Finset.sum_eq_zero fun π hπ => ?_
  have hπ' := (Finset.mem_filter.1 hπ).2
  simp only [circledEval_diagram]
  split_ifs with hF h0
  · have hpos := isJoin_pos_of_ends_eq_empty (hJ π hπ') E.pair_pair (finite_legJoin_ne π)
      (.leg (.inr ⟨0, by omega⟩) 0) (fun h => (hπ' ⟨0, by omega⟩).2
        (Sum.inr_injective (HalfEdge.leg.inj h).1)) hF
    omega
  · rfl
  · rfl

/-- `P_1` on `Â°(∅)` is not everything: the empty diagram without circles, in degree `0`, is out.
Catalogue: qt-def-the-equivalence-relations-p-n. -/
theorem exists_not_mem_completedPairingRelation :
    ∃ x : CircledJacobiSpace.Completion ℚ (.twist 0) Empty,
      x ∉ CircledJacobiSpace.completedPairingRelation ℚ (.twist 0) Empty 1 := by
  refine ⟨Pi.single (emptyDiagram (.twist 0) Empty).degree
    ⟨diagram ℚ (emptyDiagram (.twist 0) Empty) 0, diagram_mem_gradedPart ℚ _ 0⟩, fun h => ?_⟩
  have h1 := h (emptyDiagram (.twist 0) Empty).degree (Set.mem_univ _)
  rw [Pi.single_eq_same] at h1
  have h2 := pairingRelation_le_ker ℚ one_pos (Submodule.mem_comap.1 h1)
  rw [LinearMap.mem_ker, Submodule.subtype_apply] at h2
  rw [circledEval_diagram] at h2
  simp [emptyDiagram] at h2

/-- `T^n_0 = 0` for `n ≥ 1` (no partition of no points has `n` blocks). -/
theorem circleForest_zero {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 0 < n) :
    ∀ k, k = 0 → JacobiAlgebra.circleForest K n k = 0 := by
  rintro k rfl
  refine Finset.sum_eq_zero fun P hP => ?_
  have h0 : P.parts = ∅ := Finpartition.parts_eq_empty_iff.2 (by simp)
  simp only [Finset.mem_filter, h0, Finset.card_empty] at hP
  omega

/-- `T^n_m = 0` for `m < 2n` (no partition of `m` points has `n` blocks of size `≥ 2`). -/
theorem circleForest_eq_zero {K : Type*} [Field K] [CharZero K] {n m : ℕ} (h : m < 2 * n) :
    JacobiAlgebra.circleForest K n m = 0 := by
  refine Finset.sum_eq_zero fun P hP => ?_
  simp only [Finset.mem_filter] at hP
  have h2 := Finset.card_nsmul_le_sum P.parts Finset.card 2 hP.2.2
  rw [hP.2.1, P.sum_card_parts, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
  omega

/-- The chord with feet `0` and `1` on the circle of `⊔^1 S¹`. -/
def chord : JacobiDiagram (.ofLink 1) Empty where
  ends := {.foot (.inl ⟨0, Nat.one_pos⟩) 0, .foot (.inl ⟨0, Nat.one_pos⟩) 1}
  pair := Equiv.swap (.foot (.inl ⟨0, Nat.one_pos⟩) 0) (.foot (.inl ⟨0, Nat.one_pos⟩) 1)
  pair_pair _ := Equiv.swap_apply_self _ _ _
  pair_eq_self e := by
    rw [← not_iff_not, not_not, ← ne_eq, Equiv.swap_apply_ne_self_iff]
    simp
  inner_mem _ _ _ h := by simp at h

/-- The feet of `chord` on its circle are the positions `0` and `1`. -/
theorem circleFeet_chord (i : Fin (TangleSkeleton.ofLink 1).circles) :
    (chord.ends.preimage (JacobiDiagram.HalfEdge.foot (.inl i))
        fun _ _ _ _ h => (JacobiDiagram.HalfEdge.foot.inj h).2) = Finset.range 2 := by
  obtain rfl : i = ⟨0, Nat.one_pos⟩ := Fin.ext (by
    have := i.2; change _ < 1 at this; show i.1 = 0; omega)
  ext t
  simp [chord]
  omega

/-- The circle of `chord` carries two feet. -/
theorem card_circleFeet_chord (i : Fin (TangleSkeleton.ofLink 1).circles) :
    ((chord.ends.preimage (JacobiDiagram.HalfEdge.foot (.inl i))
        fun _ _ _ _ h => (JacobiDiagram.HalfEdge.foot.inj h).2)).card = 2 := by
  rw [circleFeet_chord, Finset.card_range]

/-- The `k`-th foot of `chord` in increasing order sits at position `k`. -/
theorem orderEmbOfFin_circleFeet_chord (i : Fin (TangleSkeleton.ofLink 1).circles)
    (k : Fin ((chord.ends.preimage (JacobiDiagram.HalfEdge.foot (.inl i))
        fun _ _ _ _ h => (JacobiDiagram.HalfEdge.foot.inj h).2)).card) : ((chord.ends.preimage (JacobiDiagram.HalfEdge.foot (.inl i))
        fun _ _ _ _ h => (JacobiDiagram.HalfEdge.foot.inj h).2)).orderEmbOfFin rfl k = k.1 := by
  refine (congrFun (Finset.orderEmbOfFin_unique rfl (f := Fin.val) (fun x => ?_)
    Fin.val_strictMono) k).symm
  have := x.isLt
  have := card_circleFeet_chord i
  have hmem : ∀ t, t < 2 → t ∈ (chord.ends.preimage (JacobiDiagram.HalfEdge.foot (.inl i))
      fun _ _ _ _ h => (JacobiDiagram.HalfEdge.foot.inj h).2) := fun t ht => by
    rw [circleFeet_chord]; exact Finset.mem_range.2 ht
  exact hmem _ (by omega)

/-- The chord with feet `0` and `1` on the first of two circles. -/
def chordOnFirst : JacobiDiagram (.ofLink 2) Empty where
  ends := {.foot (.inl ⟨0, Nat.two_pos⟩) 0, .foot (.inl ⟨0, Nat.two_pos⟩) 1}
  pair := Equiv.swap (.foot (.inl ⟨0, Nat.two_pos⟩) 0) (.foot (.inl ⟨0, Nat.two_pos⟩) 1)
  pair_pair _ := Equiv.swap_apply_self _ _ _
  pair_eq_self e := by
    rw [← not_iff_not, not_not, ← ne_eq, Equiv.swap_apply_ne_self_iff]
    simp
  inner_mem _ _ _ h := by simp at h

/-- On two circles the feet are told apart by their circle: the chord on the first circle has
its two feet there.
Catalogue: qt-con-the-map-n-replacing-solid-circles-by-dashed-lines. -/
theorem circleFeet_chordOnFirst_zero :
    (chordOnFirst.ends.preimage (JacobiDiagram.HalfEdge.foot (.inl ⟨0, Nat.two_pos⟩))
        fun _ _ _ _ h => (JacobiDiagram.HalfEdge.foot.inj h).2) = {0, 1} := by
  ext t
  simp [chordOnFirst]

/-- The chord on the first of two circles has no foot on the second circle.
Catalogue: qt-con-the-map-n-replacing-solid-circles-by-dashed-lines. -/
theorem circleFeet_chordOnFirst_one :
    (chordOnFirst.ends.preimage (JacobiDiagram.HalfEdge.foot (.inl ⟨1, Nat.one_lt_two⟩))
        fun _ _ _ _ h => (JacobiDiagram.HalfEdge.foot.inj h).2) = ∅ := by
  have h : (⟨1, Nat.one_lt_two⟩ : Fin (TangleSkeleton.ofLink 2).circles) ≠ ⟨0, Nat.two_pos⟩ :=
    fun h => absurd (congrArg Fin.val h) (by decide)
  ext t
  simp [chordOnFirst, h]

/-- The empty diagram has no foot on any circle.
Catalogue: qt-con-the-map-n-replacing-solid-circles-by-dashed-lines. -/
theorem circleFeet_emptyDiagram {X : TangleSkeleton} {Y : Type*} (i : Fin X.circles) :
    ((emptyDiagram X Y).ends.preimage (JacobiDiagram.HalfEdge.foot (.inl i))
        fun _ _ _ _ h => (JacobiDiagram.HalfEdge.foot.inj h).2) = ∅ := by
  ext t
  simp [emptyDiagram]

/-- The caterpillar without vertices on the points `0, 1` of `Fin m` is the strut
`.leg 0 0 — .leg 1 1`. -/
theorem caterpillar_castLE_pair {m : ℕ} (hm : 2 ≤ m) (e : HalfEdge (.twist 0) (Fin m)) :
    (caterpillar (X := .twist 0) (n := 0) (Fin.castLE hm)).pair e =
      Equiv.swap (.leg ⟨0, by omega⟩ 0) (.leg ⟨1, by omega⟩ 1) e := by
  rcases e with ⟨v, k⟩ | ⟨y, p⟩ | ⟨j, t⟩
  · simp [caterpillar, caterpillarPair, Equiv.swap_apply_of_ne_of_ne]
  · simp only [caterpillar, caterpillarPair, Equiv.swap_apply_def]
    split_ifs <;> simp_all [Fin.ext_iff]
    omega
  · exact j.elim Fin.elim0 Fin.elim0

/-- `T^1_2` is the strut between the two points. -/
theorem circleForest_one_two {K : Type*} [Field K] [CharZero K] :
    circleForest K 1 2 = RingQuot.mkAlgHom K (AlgRel K (Fin 2))
      (FreeAlgebra.ι K (caterpillar (n := 0) (Fin.castLE le_rfl))) := by
  have hne : (Finset.univ : Finset (Fin 2)) ≠ ⊥ := Finset.univ_nonempty.ne_empty
  have hfilter : (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin 2)))).filter
      (fun P => P.parts.card = 1 ∧ ∀ B ∈ P.parts, 2 ≤ B.card) = {Finpartition.indiscrete hne} := by
    ext P
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, -⟩
      obtain ⟨b, hb⟩ := Finset.card_eq_one.1 h1
      have hs := P.sup_parts
      rw [hb, Finset.sup_singleton] at hs
      ext B
      simp [hb, ← hs]
    · rintro rfl
      simp
  rw [circleForest, hfilter, Finset.sum_singleton]
  simp only [Finpartition.indiscrete_parts, Finset.prod_singleton, Finset.card_univ,
    Fintype.card_fin]
  rw [Finset.sum_range_succ, Finset.sum_range_one, dif_pos rfl, dif_neg (by omega), add_zero,
    placedTree, Fintype.sum_unique]
  have hc : treeCoeff (default : Equiv.Perm (Fin 0)) = 1 := by
    simp [treeCoeff, Equiv.Perm.descentCount]
  rw [hc, Rat.cast_one, one_smul]
  have he : ∀ (h : (Finset.univ : Finset (Fin 2)).card = 0 + 2) q,
      (Finset.univ : Finset (Fin 2)).orderEmbOfFin h q = q := fun h q =>
    (congrFun (Finset.orderEmbOfFin_unique h (f := id) (fun x => Finset.mem_univ x)
      strictMono_id) q).symm
  congr 3
  funext p
  simp only [Function.comp_apply, he]
  fin_cases p <;> rfl

/-- The strut has support the two points. -/
theorem isOnPoints_caterpillar_castLE {m : ℕ} (hm : 2 ≤ m) (h2 : m = 2) :
    (caterpillar (X := .twist 0) (n := 0) (Fin.castLE hm)).IsOnPoints := by
  subst h2
  intro i
  refine ⟨i.1, Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩),
    fun r hr => ?_⟩
  rcases Finset.mem_union.1 hr with h | h
  · obtain ⟨x, -, hx⟩ := Finset.mem_image.1 h
    cases hx
  · obtain ⟨p, -, hp⟩ := Finset.mem_image.1 h
    obtain ⟨h1, h2⟩ := HalfEdge.leg.inj hp
    rw [← h2]
    exact congrArg Fin.val h1

/-- Two disjoint transpositions compose to an involution. -/
theorem swap_mul_swap_apply_apply {α : Type*} [DecidableEq α] (a a' b b' x : α) (hab : a ≠ b)
    (hab' : a ≠ b') (ha'b : a' ≠ b) (ha'b' : a' ≠ b') :
    (Equiv.swap a a' * Equiv.swap b b') ((Equiv.swap a a' * Equiv.swap b b') x) = x := by
  have := hab.symm; have := hab'.symm; have := ha'b.symm; have := ha'b'.symm
  simp only [Equiv.Perm.mul_apply]
  rcases eq_or_ne x a with rfl | h1
  · simp [Equiv.swap_apply_of_ne_of_ne, *]
  rcases eq_or_ne x a' with rfl | h2
  · simp [Equiv.swap_apply_of_ne_of_ne, *]
  rcases eq_or_ne x b with rfl | h3
  · simp [Equiv.swap_apply_of_ne_of_ne, *]
  rcases eq_or_ne x b' with rfl | h4
  · simp [Equiv.swap_apply_of_ne_of_ne, *]
  simp [Equiv.swap_apply_of_ne_of_ne, *]

/-- Two disjoint transpositions move exactly their four points. -/
theorem swap_mul_swap_apply_ne_self_iff {α : Type*} [DecidableEq α] (a a' b b' x : α)
    (haa' : a ≠ a') (hbb' : b ≠ b') (hab : a ≠ b) (hab' : a ≠ b') (ha'b : a' ≠ b)
    (ha'b' : a' ≠ b') :
    (Equiv.swap a a' * Equiv.swap b b') x ≠ x ↔ x = a ∨ x = b ∨ x = a' ∨ x = b' := by
  have := haa'.symm; have := hbb'.symm; have := hab.symm; have := hab'.symm; have := ha'b.symm
  have := ha'b'.symm
  simp only [Equiv.Perm.mul_apply]
  rcases eq_or_ne x a with rfl | h1
  · simp [Equiv.swap_apply_of_ne_of_ne, *]
  rcases eq_or_ne x a' with rfl | h2
  · simp [Equiv.swap_apply_of_ne_of_ne, *]
  rcases eq_or_ne x b with rfl | h3
  · simp [Equiv.swap_apply_of_ne_of_ne, *]
  rcases eq_or_ne x b' with rfl | h4
  · simp [Equiv.swap_apply_of_ne_of_ne, *]
  simp [Equiv.swap_apply_of_ne_of_ne, *]

open Classical in
/-- Joining two edges `a — b`, `a' — b'` end to end (`a` to `a'`, `b` to `b'`) closes
one loop and leaves the empty diagram. -/
theorem isJoin_square {H : Type*} {p j : H → H} {a b a' b' : H}
    (ν : HalfEdge (.twist 0) Empty → H) (hν : Function.Injective ν) (hνp : ∀ e, p (ν e) = ν e)
    (hj : ∀ h, j (j h) = h) (hjQ : ∀ h, j h ≠ h ↔ h = a ∨ h = b ∨ h = a' ∨ h = b')
    (hpQ : ∀ h, p h ≠ h ↔ h = a ∨ h = b ∨ h = a' ∨ h = b') (ja : j a = a') (jb : j b = b')
    (pa : p a = b) (pb : p b = a) (pa' : p a' = b') (pb' : p b' = a') :
    IsJoin p j ν (emptyDiagram (.twist 0) Empty) 1 := by
  have ja' : j a' = a := by rw [← ja, hj]
  have jb' : j b' = b := by rw [← jb, hj]
  have hwalk : ∀ h, (h = a ∨ h = b ∨ h = a' ∨ h = b') →
      ((if j h = h then h else p (j h)) = a ∨ (if j h = h then h else p (j h)) = b ∨
        (if j h = h then h else p (j h)) = a' ∨ (if j h = h then h else p (j h)) = b') := by
    intro h hQ
    rw [if_neg ((hjQ h).2 hQ)]
    rcases hQ with rfl | rfl | rfl | rfl <;> simp [ja, jb, ja', jb', pa, pb, pa', pb']
  have hiter : ∀ h, (h = a ∨ h = b ∨ h = a' ∨ h = b') → ∀ k,
      let w := (fun h => if j h = h then h else p (j h))^[k] h
      w = a ∨ w = b ∨ w = a' ∨ w = b' := by
    intro h hQ k
    induction k with
    | zero => exact hQ
    | succ k ih => rw [Function.iterate_succ_apply']; exact hwalk _ ih
  have memT : ∀ h, (h = a ∨ h = b ∨ h = a' ∨ h = b') → j h ≠ h ∧
      ∀ k, j ((fun h => if j h = h then h else p (j h))^[k] h) ≠
        (fun h => if j h = h then h else p (j h))^[k] h :=
    fun h hQ => ⟨(hjQ h).2 hQ, fun k => (hjQ _).2 (hiter h hQ k)⟩
  refine ⟨hν, hj, fun h hh => (hpQ h).2 ((hjQ h).1 hh),
    fun h hp hjh => absurd hjh ((hjQ h).2 ((hpQ h).1 hp)),
    fun e => ⟨fun he => by simp [emptyDiagram] at he, fun he => absurd (hνp e) he.1⟩,
    fun e he => by simp [emptyDiagram] at he, ?_⟩
  rw [eq_comm, Nat.card_eq_one_iff_unique]
  have key : ∀ h (hQ : h = a ∨ h = b ∨ h = a' ∨ h = b'),
      Quot.mk (fun x y : {h // j h ≠ h ∧ ∀ k, j ((fun h => if j h = h then h else p (j h))^[k] h) ≠
        (fun h => if j h = h then h else p (j h))^[k] h} => y.1 = j x.1 ∨ y.1 = p x.1)
        ⟨h, memT h hQ⟩ = Quot.mk _ ⟨a, memT a (Or.inl rfl)⟩ := by
    intro h hQ
    have ha' : Quot.mk (fun x y : {h // j h ≠ h ∧ ∀ k, j ((fun h => if j h = h then h else
        p (j h))^[k] h) ≠ (fun h => if j h = h then h else p (j h))^[k] h} =>
          y.1 = j x.1 ∨ y.1 = p x.1) ⟨a', memT a' (by simp)⟩ = Quot.mk _ ⟨a, memT a (by simp)⟩ :=
      by apply Eq.symm; apply Quot.sound; exact Or.inl ja.symm
    rcases hQ with rfl | rfl | rfl | rfl
    · rfl
    · apply Eq.symm; apply Quot.sound; exact Or.inr pa.symm
    · exact ha'
    · refine Eq.trans ?_ ha'
      apply Eq.symm; apply Quot.sound; exact Or.inr pa'.symm
  refine ⟨⟨fun x y => ?_⟩, ⟨Quot.mk _ ⟨a, memT a (Or.inl rfl)⟩⟩⟩
  induction x using Quot.ind with | mk x => induction y using Quot.ind with | mk y =>
  exact (key x.1 ((hjQ _).1 x.2.1)).trans (key y.1 ((hjQ _).1 y.2.1)).symm

/-- `legJoin π` moves exactly the marked legs whose mark `π` moves. -/
theorem legJoin_ne_self_iff {X : TangleSkeleton} {Y : Type*} {m : ℕ} (π : Equiv.Perm (Fin m))
    (h : HalfEdge X (Y ⊕ Fin m)) : legJoin π h ≠ h ↔ ∃ i, h = .leg (.inr i) 0 ∧ π i ≠ i := by
  rcases h with ⟨v, k⟩ | ⟨y | i, _ | n⟩ | ⟨j, t⟩
  · exact ⟨fun h => absurd rfl h, fun ⟨i, hi, _⟩ => by cases hi⟩
  · exact ⟨fun h => absurd rfl h, fun ⟨i, hi, _⟩ => by cases hi⟩
  · exact ⟨fun h => absurd rfl h, fun ⟨i, hi, _⟩ => by cases hi⟩
  · refine ⟨fun h => ⟨i, rfl, fun e => h (congrArg (fun x => HalfEdge.leg (Sum.inr x) 0) e)⟩, ?_⟩
    rintro ⟨i', hi', hne⟩ e
    obtain rfl : i = i' := Sum.inr_injective (HalfEdge.leg.inj hi').1
    exact hne (Sum.inr_injective (HalfEdge.leg.inj e).1)
  · exact ⟨fun h => absurd rfl h, fun ⟨i, hi, _⟩ => by cases hi⟩
  · exact ⟨fun h => absurd rfl h, fun ⟨i, hi, _⟩ => by cases hi⟩

/-- `legJoin` of an involution is an involution. -/
theorem legJoin_legJoin {X : TangleSkeleton} {Y : Type*} {m : ℕ} (π : Equiv.Perm (Fin m))
    (hπ : ∀ i, π (π i) = i) (h : HalfEdge X (Y ⊕ Fin m)) : legJoin π (legJoin π h) = h := by
  rcases h with ⟨v, k⟩ | ⟨y | i, _ | n⟩ | ⟨j, t⟩ <;> try rfl
  exact congrArg (fun x => HalfEdge.leg (Sum.inr x) 0) (hπ i)

open Classical in
/-- `P_1` identifies every diagram with a non-empty dashed part with zero: one of its edges,
cut in two, leaves two free ends, and their one pairing gives the diagram back, beside whatever
trivial dashed circles it had. -/
theorem diagram_mem_pairingRelation_one {X : TangleSkeleton} {Y : Type*} (D : JacobiDiagram X Y)
    (hD : D.ends.Nonempty) (c : ℕ) : diagram R D c ∈ pairingRelation R X Y 1 := by
  obtain ⟨a, ha⟩ := hD
  have hab : D.pair a ≠ a := fun h => (D.pair_eq_self a).1 h ha
  have hb : D.pair a ∈ D.ends := by
    by_contra h
    exact hab (by simpa [D.pair_pair] using ((D.pair_eq_self (D.pair a)).2 h).symm)
  let ι : HalfEdge X Y → HalfEdge X (Y ⊕ Fin 2) := HalfEdge.mapLabel Sum.inl
  let L : Fin 2 → HalfEdge X (Y ⊕ Fin 2) := fun i => .leg (.inr i) 0
  have hι : Function.Injective ι := mapLabel_injective Sum.inl_injective
  let cut : HalfEdge X Y → HalfEdge X (Y ⊕ Fin 2) := fun e =>
    if e = a then L 0 else if e = D.pair a then L 1 else ι (D.pair e)
  let q : HalfEdge X (Y ⊕ Fin 2) → HalfEdge X (Y ⊕ Fin 2) := fun h =>
    match h with
    | .inner v k => cut (.inner v k)
    | .foot j s => cut (.foot j s)
    | .leg (.inl y) n => cut (.leg y n)
    | .leg (.inr i) 0 => ι (if i = 0 then a else D.pair a)
    | .leg (.inr i) (n + 1) => .leg (.inr i) (n + 1)
  have qι : ∀ e, q (ι e) = cut e := by rintro (⟨v, k⟩ | ⟨y, n⟩ | ⟨j, s⟩) <;> rfl
  have qL : ∀ i, q (L i) = ι (if i = 0 then a else D.pair a) := fun i => rfl
  have cases3 : ∀ h, (∃ e, h = ι e) ∨ (∃ i, h = L i) ∨ (q h = h ∧ ∀ e, h ≠ ι e) := by
    rintro (⟨v, k⟩ | ⟨y | i, _ | n⟩ | ⟨j, s⟩)
    · exact Or.inl ⟨.inner v k, rfl⟩
    · exact Or.inl ⟨.leg y 0, rfl⟩
    · exact Or.inl ⟨.leg y (n + 1), rfl⟩
    · exact Or.inr (Or.inl ⟨i, rfl⟩)
    · refine Or.inr (Or.inr ⟨rfl, ?_⟩)
      rintro (⟨v, k⟩ | ⟨y, m⟩ | ⟨j, s⟩) h <;> simp [ι, HalfEdge.mapLabel] at h
    · exact Or.inl ⟨.foot j s, rfl⟩
  have hne : ∀ i e, L i ≠ ι e := by
    rintro i (⟨v, k⟩ | ⟨y, m⟩ | ⟨j, s⟩) h <;> simp [L, ι, HalfEdge.mapLabel] at h
  have ιL : ∀ e i, ι e ≠ L i := fun e i => (hne i e).symm
  have fix : ∀ e, cut e = ι e ↔ e ∉ D.ends := by
    intro e
    simp only [cut]
    split_ifs with h1 h2
    · subst h1; exact iff_of_false (hne _ _) (not_not.2 ha)
    · subst h2; exact iff_of_false (hne _ _) (not_not.2 hb)
    · exact hι.eq_iff.trans (D.pair_eq_self e)
  let E : JacobiDiagram X (Y ⊕ Fin 2) :=
    { ends := D.ends.map ⟨ι, hι⟩ ∪ {L 0, L 1}
      pair := q
      pair_pair := fun h => by
        rcases cases3 h with ⟨e, rfl⟩ | ⟨i, rfl⟩ | ⟨hh, -⟩
        · rw [qι]
          simp only [cut]
          split_ifs with h1 h2
          · rw [qL, if_pos rfl, h1]
          · rw [qL, if_neg (by decide), h2]
          · rw [qι]
            simp only [cut]
            rw [if_neg, if_neg, D.pair_pair]
            · exact fun h => h1 (by simpa [D.pair_pair] using congrArg D.pair h)
            · exact fun h => h2 (by simpa [D.pair_pair] using congrArg D.pair h)
        · rw [qL, qι]
          fin_cases i <;> simp [cut, hab]
        · rw [hh, hh]
      pair_eq_self := fun h => by
        rcases cases3 h with ⟨e, rfl⟩ | ⟨i, rfl⟩ | ⟨hh, hno⟩
        · rw [qι, fix]; simp [ιL]
        · rw [qL]
          exact iff_of_false (ιL _ _) (by fin_cases i <;> simp)
        · refine iff_of_true hh ?_
          simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
            Finset.mem_insert, Finset.mem_singleton]
          rintro (⟨e, -, he⟩ | h1 | h1)
          · exact hno e he.symm
          all_goals subst h1; rw [qL] at hh; exact ιL _ _ hh
      inner_mem := fun v k k' h => by
        have key : ∀ k, HalfEdge.inner v k ∈ D.ends.map ⟨ι, hι⟩ ∪ {L 0, L 1} ↔
            HalfEdge.inner v k ∈ D.ends := fun k => by
          rw [show (HalfEdge.inner v k : HalfEdge X (Y ⊕ Fin 2)) = ι (.inner v k) from rfl]
          simp [ιL]
        exact (key k').2 (D.inner_mem v k k' ((key k).1 h)) }
  have hcard : (Finset.univ.filter fun π : Equiv.Perm (Fin (2 * 1)) =>
      ∀ i, π (π i) = i ∧ π i ≠ i).card = 1 := by decide
  refine Submodule.subset_span ⟨E, fun _ => D, fun _ => 0, c, fun i k => ?_, fun π hπ => ?_, ?_⟩
  · cases k with
    | zero => exact iff_of_true (Finset.mem_union_right _ (by fin_cases i <;> simp [L])) rfl
    | succ n => exact iff_of_false ((E.pair_eq_self _).1 rfl) n.succ_ne_zero
  · have jι : ∀ e, legJoin π (ι e) = ι e := by rintro (⟨v, k⟩ | ⟨y, n⟩ | ⟨j, s⟩) <;> rfl
    have jL : ∀ i, legJoin π (L i) = L (π i) := fun i => rfl
    have jfix : ∀ h, legJoin π h ≠ h → ∃ i, h = L i := fun h hh => by
      obtain ⟨i, hi, -⟩ := (legJoin_ne_self_iff π h).1 hh
      exact ⟨i, hi⟩
    have step : ∀ i, q (legJoin π (L i)) = ι (if i = 0 then D.pair a else a) := fun i => by
      have key : ∀ i x : Fin 2, x ≠ i → (x = 0 ↔ i ≠ 0) := by decide
      rw [jL, qL]
      congr 1
      by_cases hi : i = 0
      · rw [if_neg fun h => (key i _ (hπ i).2).1 h hi, if_pos hi]
      · rw [if_pos ((key i _ (hπ i).2).2 hi), if_neg hi]
    have jne : ∀ i, legJoin π (L i) ≠ L i := fun i h => (hπ i).2 (by simpa [jL, L] using h)
    refine ⟨hι, legJoin_legJoin π fun i => (hπ i).1, fun h hh => ?_, fun h h1 h2 => ?_,
      fun e => ?_, fun e he => ?_, ?_⟩
    · obtain ⟨i, rfl⟩ := jfix h hh
      exact ιL _ _
    · rcases cases3 h with ⟨e, rfl⟩ | ⟨i, rfl⟩ | ⟨hh, -⟩
      exacts [⟨e, rfl⟩, absurd h2 (jne i), absurd hh h1]
    · show e ∈ D.ends ↔ q (ι e) ≠ ι e ∧ legJoin π (ι e) = ι e
      rw [qι, ne_eq, fix, jι]
      simp
    · rcases eq_or_ne e a with rfl | h1
      · refine ⟨1, ?_⟩
        rw [Function.iterate_one, show E.pair (HalfEdge.mapLabel Sum.inl e) = L 0 from
          (qι e).trans (by simp [cut])]
        simp only [if_neg (jne 0)]
        exact (step 0).trans (by simp [ι])
      rcases eq_or_ne e (D.pair a) with rfl | h2
      · refine ⟨1, ?_⟩
        rw [Function.iterate_one, show E.pair (HalfEdge.mapLabel Sum.inl (D.pair a)) = L 1 from
          (qι _).trans (by simp [cut, hab])]
        simp only [if_neg (jne 1)]
        exact (step 1).trans (by simp [ι, D.pair_pair])
      · exact ⟨0, by show q (ι e) = ι (D.pair e); rw [qι]; simp [cut, h1, h2]⟩
    · rw [eq_comm, Nat.card_eq_zero]
      refine Or.inl ⟨fun x => ?_⟩
      induction x using Quot.ind with | mk x =>
      obtain ⟨i, hi⟩ := jfix x.1 x.2.1
      have h1 := x.2.2 1
      simp only [Function.iterate_one, hi, if_neg (jne i)] at h1
      exact h1 (by show legJoin π (q (legJoin π (L i))) = q (legJoin π (L i)); rw [step, jι])
  · rw [Finset.sum_const, hcard, one_smul, zero_add]

/-- Two struts with their four ends marked, `0 — 1` and `2 — 3`. -/
def twoStruts : JacobiDiagram (.twist 0) (Empty ⊕ Fin (2 * 2)) where
  ends := Finset.univ.image fun i : Fin (2 * 2) => HalfEdge.leg (.inr i) 0
  pair := legJoin (Equiv.swap 0 1 * Equiv.swap 2 3)
  pair_pair h := legJoin_legJoin _ (by decide) h
  pair_eq_self h := by
    rw [← not_iff_not, not_not, ← ne_eq, legJoin_ne_self_iff]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl, -⟩; exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨i, rfl, by revert i; decide⟩
  inner_mem v k k' h := by simp at h

open Classical in
/-- Joining each of two edges `a — b`, `a' — b'` to itself (`a` to `b`, `a'` to `b'`)
closes two loops and leaves the empty diagram. -/
theorem isJoin_two_loops {H : Type*} {p j : H → H} {a b a' b' : H}
    (ν : HalfEdge (.twist 0) Empty → H) (hν : Function.Injective ν) (hνp : ∀ e, p (ν e) = ν e)
    (hj : ∀ h, j (j h) = h) (hjQ : ∀ h, j h ≠ h ↔ h = a ∨ h = b ∨ h = a' ∨ h = b')
    (hpQ : ∀ h, p h ≠ h ↔ h = a ∨ h = b ∨ h = a' ∨ h = b') (haa' : a ≠ a') (hab' : a ≠ b')
    (hba' : b ≠ a') (hbb' : b ≠ b') (ja : j a = b) (ja' : j a' = b') (pa : p a = b)
    (pb : p b = a) (pa' : p a' = b') (pb' : p b' = a') :
    IsJoin p j ν (emptyDiagram (.twist 0) Empty) 2 := by
  have jb : j b = a := by rw [← ja, hj]
  have jb' : j b' = a' := by rw [← ja', hj]
  have hwalk : ∀ h, (h = a ∨ h = b ∨ h = a' ∨ h = b') →
      (if j h = h then h else p (j h)) = h := by
    intro h hQ
    rw [if_neg ((hjQ h).2 hQ)]
    rcases hQ with rfl | rfl | rfl | rfl <;> simp [ja, jb, ja', jb', pa, pb, pa', pb']
  have memT : ∀ h, (h = a ∨ h = b ∨ h = a' ∨ h = b') → j h ≠ h ∧
      ∀ k, j ((fun h => if j h = h then h else p (j h))^[k] h) ≠
        (fun h => if j h = h then h else p (j h))^[k] h :=
    fun h hQ => ⟨(hjQ h).2 hQ, fun k => by
      rw [Function.iterate_fixed (hwalk h hQ)]; exact (hjQ h).2 hQ⟩
  refine ⟨hν, hj, fun h hh => (hpQ h).2 ((hjQ h).1 hh),
    fun h hp hjh => absurd hjh ((hjQ h).2 ((hpQ h).1 hp)),
    fun e => ⟨fun he => by simp [emptyDiagram] at he, fun he => absurd (hνp e) he.1⟩,
    fun e he => by simp [emptyDiagram] at he, ?_⟩
  rw [eq_comm, Nat.card_eq_two_iff]
  -- the loop through `a` and `b` is told from the other by `h = a ∨ h = b`
  have hg : ∀ x y : {h // j h ≠ h ∧ ∀ k, j ((fun h => if j h = h then h else p (j h))^[k] h) ≠
      (fun h => if j h = h then h else p (j h))^[k] h}, (y.1 = j x.1 ∨ y.1 = p x.1) →
      (x.1 = a ∨ x.1 = b) = (y.1 = a ∨ y.1 = b) := by
    intro x y hxy
    have hy : y.1 = p x.1 := by
      rcases hxy with h | h
      · rcases (hjQ _).1 x.2.1 with e | e | e | e <;> rw [h, e] <;>
          simp [ja, jb, ja', jb', pa, pb, pa', pb']
      · exact h
    rcases (hjQ _).1 x.2.1 with e | e | e | e
    · rw [hy, e, pa]; simp
    · rw [hy, e, pb]; simp
    · rw [hy, e, pa']; simp [haa'.symm, hba'.symm, hab'.symm, hbb'.symm]
    · rw [hy, e, pb']; simp [haa'.symm, hba'.symm, hab'.symm, hbb'.symm]
  refine ⟨Quot.mk _ ⟨a, memT a (Or.inl rfl)⟩, Quot.mk _ ⟨a', memT a' (by simp)⟩, fun h => ?_, ?_⟩
  · have h1 := congrArg (Quot.lift (fun x : {h // j h ≠ h ∧
      ∀ k, j ((fun h => if j h = h then h else p (j h))^[k] h) ≠
        (fun h => if j h = h then h else p (j h))^[k] h} => (x.1 = a ∨ x.1 = b)) hg) h
    simp only [true_or, eq_iff_iff, true_iff] at h1
    rcases h1 with h1 | h1
    · exact haa' h1.symm
    · exact hba' h1.symm
  · refine Set.eq_univ_of_forall fun q => ?_
    induction q using Quot.ind with | mk x => ?_
    rcases (hjQ _).1 x.2.1 with e | e | e | e
    · exact Or.inl (congrArg _ (Subtype.ext e))
    · refine Or.inl ?_
      apply Eq.symm; apply Quot.sound; exact Or.inl (by rw [e, ja])
    · exact Or.inr (congrArg _ (Subtype.ext e))
    · refine Or.inr ?_
      apply Eq.symm; apply Quot.sound; exact Or.inl (by rw [e, ja'])

/-- The marked legs are the legs `leg (inr i) 0`, `i = 0, 1, 2, 3`. -/
theorem exists_marked_iff (h : HalfEdge (.twist 0) (Empty ⊕ Fin (2 * 2))) :
    (∃ i : Fin (2 * 2), h = .leg (.inr i) 0) ↔ h = .leg (.inr 0) 0 ∨ h = .leg (.inr 1) 0 ∨
      h = .leg (.inr 2) 0 ∨ h = .leg (.inr 3) 0 := by
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · rintro (rfl | rfl | rfl | rfl) <;> exact ⟨_, rfl⟩

set_option maxRecDepth 100000 in
/-- The three pairings of four points. -/
theorem pairings_four (π : Equiv.Perm (Fin (2 * 2))) (hπ : ∀ i, π (π i) = i ∧ π i ≠ i) :
    π = Equiv.swap 0 1 * Equiv.swap 2 3 ∨ π = Equiv.swap 0 2 * Equiv.swap 1 3 ∨
      π = Equiv.swap 0 3 * Equiv.swap 1 2 := by
  revert π; decide

set_option maxRecDepth 100000 in
/-- `P_2` at two struts: of the three ways to join their four ends in pairs, one closes both
struts (two trivial dashed circles) and two make one long circle, so `P_2` kills two circles
plus twice one circle, beside any `c` further circles. Fails for the sum over the pairings
with a wrong circle count.
Catalogue: qt-def-the-equivalence-relations-p-n. -/
theorem two_struts_mem_pairingRelation_two (c : ℕ) :
    diagram R (emptyDiagram (.twist 0) Empty) (c + 2) +
        (2 : R) • diagram R (emptyDiagram (.twist 0) Empty) (c + 1) ∈
      pairingRelation R (.twist 0) Empty 2 := by
  have hF : (Finset.univ.filter fun π : Equiv.Perm (Fin (2 * 2)) =>
      ∀ i, π (π i) = i ∧ π i ≠ i) = {Equiv.swap 0 1 * Equiv.swap 2 3,
        Equiv.swap 0 2 * Equiv.swap 1 3, Equiv.swap 0 3 * Equiv.swap 1 2} := by decide
  have hν : ∀ (σ : Equiv.Perm (Fin (2 * 2))) (e : HalfEdge (.twist 0) Empty),
      legJoin σ (HalfEdge.mapLabel (Sum.inl (β := Fin (2 * 2))) e) =
        HalfEdge.mapLabel Sum.inl e := by
    intro σ e
    by_contra hne
    obtain ⟨i, hi, -⟩ := (legJoin_ne_self_iff σ _).1 hne
    exact mapLabel_inl_ne_leg_inr e i 0 hi
  have hQ : ∀ (σ : Equiv.Perm (Fin (2 * 2))), (∀ i, σ i ≠ i) →
      ∀ h : HalfEdge (.twist 0) (Empty ⊕ Fin (2 * 2)), legJoin σ h ≠ h ↔
        h = .leg (.inr 0) 0 ∨ h = .leg (.inr 1) 0 ∨ h = .leg (.inr 2) 0 ∨ h = .leg (.inr 3) 0 := by
    intro σ hσ h
    rw [legJoin_ne_self_iff, ← exists_marked_iff]
    exact ⟨fun ⟨i, hi, _⟩ => ⟨i, hi⟩, fun ⟨i, hi⟩ => ⟨i, hi, hσ i⟩⟩
  refine Submodule.subset_span ⟨twoStruts, fun _ => emptyDiagram _ _,
    fun π => if π = Equiv.swap 0 1 * Equiv.swap 2 3 then 2 else 1, c, ?_, ?_, ?_⟩
  · intro i k
    simp only [twoStruts, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i', hi'⟩ => (HalfEdge.leg.inj hi').2.symm, fun hk => ⟨i, by rw [hk]⟩⟩
  · intro π hπ
    have hinj : Function.Injective (HalfEdge.mapLabel (X := .twist 0)
        (Sum.inl : Empty → Empty ⊕ Fin (2 * 2))) := mapLabel_injective Sum.inl_injective
    rcases pairings_four π hπ with rfl | rfl | rfl
    · beta_reduce
      rw [if_pos rfl]
      exact isJoin_two_loops (a := .leg (.inr 0) 0) (b := .leg (.inr 1) 0)
        (a' := .leg (.inr 2) 0) (b' := .leg (.inr 3) 0) _ hinj
        (hν (Equiv.swap 0 1 * Equiv.swap 2 3)) (legJoin_legJoin _ (by decide))
        (hQ (Equiv.swap 0 1 * Equiv.swap 2 3) (by decide))
        (hQ (Equiv.swap 0 1 * Equiv.swap 2 3) (by decide)) (by decide)
        (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl
    · beta_reduce
      rw [if_neg (by decide)]
      exact isJoin_square (a := .leg (.inr 0) 0) (b := .leg (.inr 1) 0)
        (a' := .leg (.inr 2) 0) (b' := .leg (.inr 3) 0) _ hinj
        (hν (Equiv.swap 0 1 * Equiv.swap 2 3)) (legJoin_legJoin _ (by decide))
        (hQ (Equiv.swap 0 2 * Equiv.swap 1 3) (by decide))
        (hQ (Equiv.swap 0 1 * Equiv.swap 2 3) (by decide)) rfl rfl rfl rfl rfl rfl
    · beta_reduce
      rw [if_neg (by decide)]
      exact isJoin_square (a := .leg (.inr 0) 0) (b := .leg (.inr 1) 0)
        (a' := .leg (.inr 3) 0) (b' := .leg (.inr 2) 0) _ hinj
        (hν (Equiv.swap 0 1 * Equiv.swap 2 3)) (legJoin_legJoin _ (by decide))
        (fun h => (hQ (Equiv.swap 0 3 * Equiv.swap 1 2) (by decide) h).trans (by tauto))
        (fun h => (hQ (Equiv.swap 0 1 * Equiv.swap 2 3) (by decide) h).trans (by tauto))
        rfl rfl rfl rfl rfl rfl
  · rw [hF, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    beta_reduce
    rw [if_pos rfl, if_neg (by decide), if_neg (by decide), two_smul, add_comm 2 c, add_comm 1 c]

/-- `P_2` on `Â°(∅)` at two struts: two trivial dashed circles plus twice one circle, placed in
their degree, lie in it.
Catalogue: qt-def-the-equivalence-relations-p-n. -/
theorem exists_two_struts_mem_completedPairingRelation_two :
    ∃ x : CircledJacobiSpace.Completion ℚ (.twist 0) Empty,
      (x (emptyDiagram (.twist 0) Empty).degree : CircledJacobiSpace ℚ (.twist 0) Empty) =
        diagram ℚ (emptyDiagram (.twist 0) Empty) 2 +
          (2 : ℚ) • diagram ℚ (emptyDiagram (.twist 0) Empty) 1 ∧
      x ∈ CircledJacobiSpace.completedPairingRelation ℚ (.twist 0) Empty 2 := by
  refine ⟨Pi.single (emptyDiagram (.twist 0) Empty).degree
    ⟨diagram ℚ (emptyDiagram (.twist 0) Empty) 2 +
      (2 : ℚ) • diagram ℚ (emptyDiagram (.twist 0) Empty) 1,
      Submodule.add_mem _ (diagram_mem_gradedPart ℚ _ 2)
        (Submodule.smul_mem _ _ (diagram_mem_gradedPart ℚ _ 1))⟩, ?_, fun d _ => ?_⟩
  · rw [Pi.single_eq_same]
  · by_cases hd : d = (emptyDiagram (.twist 0) Empty).degree
    · subst hd
      rw [Pi.single_eq_same]
      exact two_struts_mem_pairingRelation_two ℚ 0
    · rw [Pi.single_eq_of_ne hd]
      exact Submodule.zero_mem _

/-- `P_1` on `Â°(∅)` asks `P_1` of every component, also of the one of degree `0`: the empty
diagram without circles, alone in degree `0`, is not in it, although `P_0` is everything. Fails
if the component of degree `d` is tested against `P_d`.
Catalogue: qt-def-the-equivalence-relations-p-n. -/
theorem single_empty_not_mem_completedPairingRelation_one :
    (Pi.single (emptyDiagram (.twist 0) Empty).degree
        ⟨diagram ℚ (emptyDiagram (.twist 0) Empty) 0, diagram_mem_gradedPart ℚ _ 0⟩ :
        CircledJacobiSpace.Completion ℚ (.twist 0) Empty) ∉
      CircledJacobiSpace.completedPairingRelation ℚ (.twist 0) Empty 1 := by
  intro h
  have h1 := h (emptyDiagram (.twist 0) Empty).degree (Set.mem_univ _)
  rw [Pi.single_eq_same] at h1
  have h2 := pairingRelation_le_ker ℚ one_pos (Submodule.mem_comap.1 h1)
  rw [LinearMap.mem_ker, Submodule.subtype_apply] at h2
  rw [circledEval_diagram] at h2
  simp [emptyDiagram] at h2

/-- `P_2` on `Â°(∅)` is not everything either: the empty diagram without circles, alone in degree
`0`, is not in it.
Catalogue: qt-def-the-equivalence-relations-p-n. -/
theorem single_empty_not_mem_completedPairingRelation_two :
    (Pi.single (emptyDiagram (.twist 0) Empty).degree
        ⟨diagram ℚ (emptyDiagram (.twist 0) Empty) 0, diagram_mem_gradedPart ℚ _ 0⟩ :
        CircledJacobiSpace.Completion ℚ (.twist 0) Empty) ∉
      CircledJacobiSpace.completedPairingRelation ℚ (.twist 0) Empty 2 := by
  intro h
  have h1 := h (emptyDiagram (.twist 0) Empty).degree (Set.mem_univ _)
  rw [Pi.single_eq_same] at h1
  have h2 := pairingRelation_le_ker ℚ two_pos (Submodule.mem_comap.1 h1)
  rw [LinearMap.mem_ker, Submodule.subtype_apply] at h2
  rw [circledEval_diagram] at h2
  simp [emptyDiagram] at h2

/-- On a circle, the chord `0 3` around the chord `1 2` is isolated (its outer arc is empty).
Catalogue: qt-def-isolated-chord-2. -/
theorem isIsolatedChord_around :
    (twoChords (X := .ofLink 1) (.inl ⟨0, by decide⟩) 0 3 1 2 (by omega)).IsIsolatedChord
      (.inl ⟨0, by decide⟩) 0 3 :=
  ⟨by omega, by simp [twoChords, chordMate], Or.inr ⟨rfl, fun s hs => by
    simp [twoChords]; omega⟩⟩

/-- On an arc, the chord `0 2` crossing the chord `1 3` is not isolated.
Catalogue: qt-def-isolated-chord-2. -/
theorem not_isIsolatedChord_crossing :
    ¬ (twoChords (X := .twist 1) (.inr ⟨0, by decide⟩) 0 2 1 3 (by omega)).IsIsolatedChord
      (.inr ⟨0, by decide⟩) 0 2 := by
  rintro ⟨-, -, h | ⟨h, -⟩⟩
  · exact h 1 (by omega) (by omega) (by simp [twoChords])
  · exact absurd h (by decide)

/-- Without solid circles `L_{<2n}` is `0` (arcs carry no such relation).
Catalogue: qt-def-the-relation-l-2n. -/
theorem fewFeetRelation_eq_bot {X : TangleSkeleton} {Y : Type*} (hX : X.circles = 0) (n : ℕ) :
    fewFeetRelation R X Y n = ⊥ := by
  rw [fewFeetRelation, Submodule.span_eq_bot]
  rintro x ⟨D, c, i, -, -⟩
  exact absurd i.2 (by omega)

/-- A circle with four feet (two chords) is killed by `L_{<6}`: feet, not chords, are counted.
Catalogue: qt-def-the-relation-l-2n. -/
theorem twoChords_mem_fewFeetRelation :
    diagram R (twoChords (X := .ofLink 1) (.inl ⟨0, by decide⟩) 0 3 1 2 (by omega)) 0 ∈
      fewFeetRelation R (.ofLink 1) Empty 3 := by
  refine Submodule.subset_span ⟨_, 0, ⟨0, by decide⟩, ?_, rfl⟩
  have : ((twoChords (X := .ofLink 1) (.inl ⟨0, by decide⟩) 0 3 1 2 (by omega)).ends.preimage (JacobiDiagram.HalfEdge.foot (.inl ⟨0, by decide⟩))
      fun _ _ _ _ h => (JacobiDiagram.HalfEdge.foot.inj h).2) = {0, 3, 1, 2} := by
    ext t; simp [twoChords]
  rw [this]; decide

/-- Modulo `O_n`, `c` trivial dashed circles are the scalar `(-2n)^c`.
Catalogue: qt-def-the-relation-o-n. -/
theorem mkQ_diagram_trivialCircleRelation {X : TangleSkeleton} {Y : Type*} (n : ℕ)
    (D : JacobiDiagram X Y) (c : ℕ) :
    (trivialCircleRelation R X Y n).mkQ (diagram R D c) =
      (-(2 * n : R)) ^ c • (trivialCircleRelation R X Y n).mkQ (diagram R D 0) := by
  induction c with
  | zero => rw [pow_zero, one_smul]
  | succ c ih =>
    have h : (trivialCircleRelation R X Y n).mkQ
        (diagram R D (c + 1) + (2 * n : R) • diagram R D c) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨D, c, rfl⟩)
    rw [map_add, map_smul, add_eq_zero_iff_eq_neg] at h
    rw [h, ih, smul_smul, ← neg_smul, pow_succ]
    congr 1; ring

/-- `O_n` does not collapse `A°(X)`: the empty diagram survives modulo `O_n` (nontrivial `R`).
Catalogue: qt-def-the-relation-o-n. -/
theorem mkQ_emptyDiagram_ne_zero [Nontrivial R] {X : TangleSkeleton} {Y : Type*} (n : ℕ) :
    (trivialCircleRelation R X Y n).mkQ (diagram R (emptyDiagram X Y) 0) ≠ 0 := by
  have hle : trivialCircleRelation R X Y n ≤
      LinearMap.ker (circledEval R fun c => (-(2 * n : R)) ^ c) := by
    refine Submodule.span_le.2 ?_
    rintro x ⟨D, c, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_add, map_smul, circledEval_diagram,
      circledEval_diagram]
    split_ifs
    · rw [smul_eq_mul]; ring
    · simp
  intro h
  have := hle ((Submodule.Quotient.mk_eq_zero _).1 h)
  rw [LinearMap.mem_ker, circledEval_diagram] at this
  simp [emptyDiagram] at this

/-- The θ-graph is a connected vacuum diagram.
Catalogue: qt-def-connected-part-a-conn-and-its-completion-conn. -/
theorem theta_isConnectedVacuum : (thetas 1).IsConnectedVacuum := by
  have hmem : ∀ e ∈ (thetas 1).ends, ∃ v k, e = .inner v k ∧ v < 2 := fun e he => by
    obtain ⟨⟨v, k⟩, hvk, rfl⟩ := Finset.mem_image.1 he
    exact ⟨v, k, rfl, Finset.mem_range.1 (Finset.mem_product.1 hvk).1⟩
  refine ⟨⟨.inner 0 0, (inner_mem_thetas_iff 1 0 0).2 (by omega)⟩, fun e he e' he' => ?_⟩
  obtain ⟨v, k, rfl, hv⟩ := hmem e he
  obtain ⟨v', k', rfl, hv'⟩ := hmem e' he'
  by_cases hvv : v = v'
  · subst hvv; exact .single (Or.inr ⟨v, k, k', rfl, rfl⟩)
  · refine Relation.ReflTransGen.head (b := .inner v' k) (Or.inl ?_)
      (.single (Or.inr ⟨v', k, k', rfl, rfl⟩))
    show HalfEdge.inner v' k = .inner (thetaMate 1 v) k
    simp only [thetaMate, HalfEdge.inner.injEq, and_true]; split_ifs <;> omega

/-- `IsConnectedVacuum` is Vogel's `JacobiDiagram.IsConnected` on vacuum diagrams.
Catalogue: qt-def-connected-part-a-conn-and-its-completion-conn. -/
theorem isConnectedVacuum_iff_isConnected (D : JacobiDiagram (.twist 0) Empty) :
    D.IsConnectedVacuum ↔ D.IsConnected :=
  Iff.rfl

/-- The θ-graph spans a line of `A(φ)^conn`.
Catalogue: qt-def-connected-part-a-conn-and-its-completion-conn. -/
theorem theta_mem_connectedPart :
    RingQuot.mkAlgHom R (AlgRel R Empty) (FreeAlgebra.ι R (thetas 1)) ∈ connectedPart R :=
  Submodule.subset_span ⟨_, theta_isConnectedVacuum, rfl⟩

/-- Two disjoint θ-graphs are not a connected vacuum diagram.
Catalogue: qt-def-connected-part-a-conn-and-its-completion-conn. -/
theorem not_isConnectedVacuum_thetas_two : ¬ (thetas 2).IsConnectedVacuum := by
  rintro ⟨-, h⟩
  have hpath := h (.inner 0 0) ((inner_mem_thetas_iff 2 0 0).2 (by omega)) (.inner 2 0)
    ((inner_mem_thetas_iff 2 2 0).2 (by omega))
  have inv : ∀ b, Relation.ReflTransGen (fun a b => b = (thetas 2).pair a ∨
      ∃ v k k', a = .inner v k ∧ b = .inner v k') (.inner 0 0) b →
      ∃ v k, b = .inner v k ∧ v < 2 := by
    intro b hb
    induction hb with
    | refl => exact ⟨0, 0, rfl, by omega⟩
    | tail _ hst ih =>
      obtain ⟨v, k, rfl, hv⟩ := ih
      rcases hst with rfl | ⟨w, k1, k2, hw, rfl⟩
      · refine ⟨thetaMate 2 v, k, rfl, ?_⟩
        simp only [thetaMate]; split_ifs <;> omega
      · obtain ⟨rfl, -⟩ := HalfEdge.inner.inj hw
        exact ⟨v, k2, rfl, hv⟩
  obtain ⟨v, k, hvk, hv⟩ := inv _ hpath
  have := (HalfEdge.inner.inj hvk).1
  omega

/-- The empty diagram is not connected (`A(φ)^conn` has no degree-`0` part).
Catalogue: qt-def-connected-part-a-conn-and-its-completion-conn. -/
theorem not_isConnectedVacuum_empty : ¬ (emptyDiagram (.twist 0) Empty).IsConnectedVacuum := by
  rintro ⟨⟨e, he⟩, -⟩
  simp [emptyDiagram] at he

/-- `A(φ)^conn` lies in `Â(φ)^conn` through the completion map.
Catalogue: qt-def-connected-part-a-conn-and-its-completion-conn. -/
theorem toCompletion_mem_completedConnectedPart {x : JacobiAlgebra R Empty}
    (hx : x ∈ connectedPart R) : toCompletion R Empty x ∈ completedConnectedPart R :=
  fun _ _ => Submodule.mem_map_of_mem hx

/-- Example: the θ-graph is a connected diagram, and its class lies in `Â(φ)^conn`.
Catalogue: qt-def-connected-part-a-conn-and-its-completion-conn. -/
theorem theta_mem_completedConnectedPart :
    (thetas 1).IsConnectedVacuum ∧
      toCompletion R Empty (RingQuot.mkAlgHom R (AlgRel R Empty) (FreeAlgebra.ι R (thetas 1))) ∈
        completedConnectedPart R :=
  ⟨theta_isConnectedVacuum, toCompletion_mem_completedConnectedPart R (theta_mem_connectedPart R)⟩

/-- Non-example: the unit, the class of the empty diagram, does not lie in `Â(φ)^conn` (over a
nonzero ring): modulo the diagrams of positive degree the connected diagrams vanish, and the unit
does not. -/
theorem one_notMem_completedConnectedPart [Nontrivial R] :
    (1 : VacuumJacobiAlgebra R) ∉ completedConnectedPart R := by
  intro h
  obtain ⟨x, hx, hx1⟩ := h 1 (Set.mem_univ 1)
  have hker : connectedPart R ≤ LinearMap.ker
      ((TrivSqZeroExt.fstHom R R R).comp (endsCharacter R Empty)).toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨D, hD, rfl⟩
    have h0 : D.ends.card ≠ 0 := fun h0 => hD.1.ne_empty (Finset.card_eq_zero.1 h0)
    rw [SetLike.mem_coe, LinearMap.mem_ker, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
      endsCharacter_diagram, endsWeight, if_neg h0]
    split_ifs
    · exact DualNumber.fst_eps
    · exact map_zero _
  have hx0 : (endsCharacter R Empty x).fst = 0 := LinearMap.mem_ker.1 (hker hx)
  have hmem : x - 1 ∈ degreeIdeal R Empty 1 :=
    (Ideal.Quotient.mk_eq_mk_iff_sub_mem x 1).1 hx1
  have h1 := fst_endsCharacter_eq_zero R Empty hmem
  rw [map_sub, map_one, TrivSqZeroExt.fst_sub, hx0, TrivSqZeroExt.fst_one, zero_sub,
    neg_eq_zero] at h1
  exact one_ne_zero h1

/-- The closed chain of one bubble is the θ-graph.
Catalogue: qt-def-connected-part-a-conn-and-its-completion-conn. -/
theorem bubbleChain_one : bubbleChain 1 = thetas 1 := by
  refine JacobiDiagram.ext rfl (funext fun e => ?_)
  rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
  · change HalfEdge.inner (bubbleChainMate 1 v k) k = HalfEdge.inner (thetaMate 1 v) k
    congr 1
    unfold bubbleChainMate thetaMate
    split_ifs <;> omega
  · rfl
  · rfl

/-- Infinite sums of connected graphs in `Â(φ)^conn`. The closed chain of `d ≥ 1` bubbles
(vertices `2 i` and `2 i + 1` joined by two edges, vertex `2 i + 1` joined to vertex `2 i + 2`,
cyclically) is a connected diagram of degree `d`; for any coefficients `a 0, a 1, …` the formal
sum of the chains of `d + 1` bubbles with the coefficients `a d`, whose class modulo the
diagrams of degree at least `n` is the combination of the chains of at most `n` bubbles, lies
in `Â(φ)^conn`.
Catalogue: qt-def-connected-part-a-conn-and-its-completion-conn. -/
theorem bubbleChainSeries_mem_completedConnectedPart (a : ℕ → R) :
    (∀ d, 1 ≤ d → (bubbleChain d).IsConnectedVacuum ∧ (bubbleChain d).degree = d) ∧
      (∀ n, (bubbleChainSeries R a).1 n = Ideal.Quotient.mk (degreeIdeal R Empty n)
        (∑ d ∈ Finset.range n,
          a d • RingQuot.mkAlgHom R (AlgRel R Empty) (FreeAlgebra.ι R (bubbleChain (d + 1))))) ∧
      bubbleChainSeries R a ∈ completedConnectedPart R :=
  ⟨fun d hd => ⟨bubbleChain_connected hd, degree_bubbleChain d⟩, fun _ => rfl,
    fun n _ => Submodule.mem_map_of_mem (bubbleChainSum_mem_span R a n)⟩

/-- The product over the degrees: over a domain of characteristic zero the formal sums of the
closed chains of bubbles with different coefficients are different elements of `Â(φ)^conn`, so
`Â(φ)^conn` holds a copy of the product of one line for each positive degree (the `so(3)`
weight of every chain is positive and reads the coefficients off).
Catalogue: qt-def-connected-part-a-conn-and-its-completion-conn. -/
theorem bubbleChainSeries_eq_iff [CharZero R] [NoZeroDivisors R] (a b : ℕ → R) :
    bubbleChainSeries R a ∈ completedConnectedPart R ∧
      (bubbleChainSeries R a = bubbleChainSeries R b ↔ a = b) :=
  ⟨(bubbleChainSeries_mem_completedConnectedPart R a).2.2,
    fun h => bubbleChainSeries_injective h, fun h => h ▸ rfl⟩

/-- The completion is more than the image of the span: over a ring of characteristic zero the
formal sum of all the closed chains of bubbles, each with the coefficient `1`, lies in
`Â(φ)^conn` and is not the class of any element of the uncompleted algebra `A(φ)`, so of none
of `A(φ)^conn`: the graded `so(3)` weight of such an element is a polynomial.
Catalogue: qt-def-connected-part-a-conn-and-its-completion-conn. -/
theorem bubbleChainSeries_one_notMem_range_toCompletion [CharZero R] :
    bubbleChainSeries R 1 ∈ completedConnectedPart R ∧
      bubbleChainSeries R 1 ∉ Set.range (toCompletion R Empty) :=
  ⟨(bubbleChainSeries_mem_completedConnectedPart R 1).2.2, bubbleChainSeries_one_notMem_range⟩

/-- Over a ring of characteristic zero `Â(φ)^conn` is strictly larger than the image of
`A(φ)^conn` in the completion.
Catalogue: qt-def-connected-part-a-conn-and-its-completion-conn. -/
theorem map_connectedPart_lt_completedConnectedPart [CharZero R] :
    (connectedPart R).map (toCompletion R Empty).toLinearMap < completedConnectedPart R := by
  refine lt_of_le_of_ne ?_ fun h => ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact toCompletion_mem_completedConnectedPart R hx
  · have h1 := (bubbleChainSeries_mem_completedConnectedPart R 1).2.2
    rw [← h] at h1
    obtain ⟨y, -, hy⟩ := h1
    exact bubbleChainSeries_one_notMem_range ⟨y, hy⟩

/-- The edges of the second of two disjoint θ-graphs. -/
def secondThetaPair : HalfEdge (.twist 0) Empty → HalfEdge (.twist 0) Empty
  | .inner v k => .inner (if v = 2 then 3 else if v = 3 then 2 else v) k
  | e => e

theorem inner_mem_secondTheta_iff (v : ℕ) (k : Fin 3) :
    HalfEdge.inner v k ∈ ((Finset.Ico 2 4 ×ˢ Finset.univ).image
      fun x : ℕ × Fin 3 => (.inner x.1 x.2 : HalfEdge (.twist 0) Empty)) ↔ 2 ≤ v ∧ v < 4 := by
  simp

/-- The second of two disjoint θ-graphs, the vertices `2` and `3` joined slot by
slot. -/
def secondTheta : JacobiDiagram (.twist 0) Empty where
  ends := (Finset.Ico 2 4 ×ˢ Finset.univ).image fun x : ℕ × Fin 3 => .inner x.1 x.2
  pair := secondThetaPair
  pair_pair e := by
    rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
    · simp only [secondThetaPair, HalfEdge.inner.injEq, and_true]; split_ifs <;> omega
    · exact y.elim
    · exact j.elim Fin.elim0 Fin.elim0
  pair_eq_self e := by
    rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
    · rw [inner_mem_secondTheta_iff]
      simp only [secondThetaPair, HalfEdge.inner.injEq, and_true]
      split_ifs <;> constructor <;> intro <;> omega
    · exact y.elim
    · exact j.elim Fin.elim0 Fin.elim0
  inner_mem v k k' h := by rw [inner_mem_secondTheta_iff] at h ⊢; exact h

/-- Two disjoint θ-graphs are the disjoint union of the θ-graph on the vertices `0` and `1` and
the θ-graph on the vertices `2` and `3`. -/
theorem isDisjUnion_thetas_two : IsDisjUnion (thetas 1) secondTheta (thetas 2) := by
  have hmem1 : ∀ e ∈ (thetas 1).ends, ∃ v k, e = .inner v k ∧ v < 2 := fun e he => by
    obtain ⟨⟨v, k⟩, hvk, rfl⟩ := Finset.mem_image.1 he
    exact ⟨v, k, rfl, Finset.mem_range.1 (Finset.mem_product.1 hvk).1⟩
  have hmem2 : ∀ e ∈ secondTheta.ends, ∃ v k, e = .inner v k ∧ 2 ≤ v ∧ v < 4 := fun e he => by
    obtain ⟨⟨v, k⟩, hvk, rfl⟩ := Finset.mem_image.1 he
    exact ⟨v, k, rfl, Finset.mem_Ico.1 (Finset.mem_product.1 hvk).1⟩
  refine ⟨Finset.disjoint_left.2 fun e h1 h2 => ?_, fun e => ?_, fun e he => ?_, fun e he => ?_⟩
  · obtain ⟨v, k, rfl, hv⟩ := hmem1 e h1
    obtain ⟨v', k', hvk, hv'⟩ := hmem2 _ h2
    have := (HalfEdge.inner.inj hvk).1
    omega
  · rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
    · have h1 : HalfEdge.inner v k ∈ (thetas 1).ends ↔ v < 2 * 1 := inner_mem_thetas_iff 1 v k
      have h2 : HalfEdge.inner v k ∈ (thetas 2).ends ↔ v < 2 * 2 := inner_mem_thetas_iff 2 v k
      have h3 : HalfEdge.inner v k ∈ secondTheta.ends ↔ 2 ≤ v ∧ v < 4 :=
        inner_mem_secondTheta_iff v k
      rw [h1, h2, h3]
      omega
    · exact y.elim
    · exact j.elim Fin.elim0 Fin.elim0
  · obtain ⟨v, k, rfl, hv⟩ := hmem1 e he
    change HalfEdge.inner (thetaMate 2 v) k = HalfEdge.inner (thetaMate 1 v) k
    congr 1
    unfold thetaMate
    split_ifs <;> omega
  · obtain ⟨v, k, rfl, hv⟩ := hmem2 e he
    change HalfEdge.inner (thetaMate 2 v) k =
      HalfEdge.inner (if v = 2 then 3 else if v = 3 then 2 else v) k
    congr 1
    unfold thetaMate
    split_ifs <;> omega

/-- The `so(3)` weight of two disjoint θ-graphs is `36`, the square of that of the θ-graph. -/
theorem soThreeWeight_thetas_two : (thetas 2).soThreeWeight = 36 := by
  have h1 : (thetas 1).soThreeWeight = 6 := by
    refine soThreeWeight_theta (u := 0) (w := 1) (by decide) (fun e => ?_) fun k => rfl
    rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
    · rw [show (HalfEdge.inner v k ∈ (thetas 1).ends ↔ v < 2 * 1) from
        inner_mem_thetas_iff 1 v k]
      constructor
      · intro hv
        have hv' : v = 0 ∨ v = 1 := by omega
        rcases hv' with rfl | rfl
        · exact ⟨k, Or.inl rfl⟩
        · exact ⟨k, Or.inr rfl⟩
      · rintro ⟨k', h | h⟩ <;> · have := (HalfEdge.inner.inj h).1; omega
    · exact y.elim
    · exact j.elim Fin.elim0 Fin.elim0
  have h2 : secondTheta.soThreeWeight = 6 := by
    refine soThreeWeight_theta (u := 2) (w := 3) (by decide) (fun e => ?_) fun k => rfl
    rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
    · rw [show (HalfEdge.inner v k ∈ secondTheta.ends ↔ 2 ≤ v ∧ v < 4) from
        inner_mem_secondTheta_iff v k]
      constructor
      · intro hv
        have hv' : v = 2 ∨ v = 3 := by omega
        rcases hv' with rfl | rfl
        · exact ⟨k, Or.inl rfl⟩
        · exact ⟨k, Or.inr rfl⟩
      · rintro ⟨k', h | h⟩ <;> · have := (HalfEdge.inner.inj h).1; omega
    · exact y.elim
    · exact j.elim Fin.elim0 Fin.elim0
  rw [isDisjUnion_thetas_two.soThreeWeight_eq, h1, h2]
  rfl

/-- Non-example: a disconnected diagram. Two disjoint θ-graphs are not a connected diagram, and
over a ring of characteristic zero their class does not lie in `Â(φ)^conn`: modulo the diagrams
of degree above `2` it is not a combination of connected diagrams. (The `so(3)` weight counted
once for each union of components is at least four times the `so(3)` weight on a disjoint
union of two diagrams and twice on a connected diagram, and the `so(3)` weight of two θ-graphs
is `36`.)
Catalogue: qt-def-connected-part-a-conn-and-its-completion-conn. -/
theorem thetas_two_notMem_completedConnectedPart [CharZero R] :
    ¬ (thetas 2).IsConnectedVacuum ∧
      toCompletion R Empty (RingQuot.mkAlgHom R (AlgRel R Empty) (FreeAlgebra.ι R (thetas 2))) ∉
        completedConnectedPart R := by
  refine ⟨not_isConnectedVacuum_thetas_two, fun h => ?_⟩
  obtain ⟨y, hy, hy1⟩ := h ((thetas 2).degree + 1) (Set.mem_univ _)
  refine sub_diagram_notMem_degreeIdeal ?_ ?_ hy
    ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).1 hy1)
  · rw [soThreeWeight_thetas_two]
    decide
  · have h4 := isDisjUnion_thetas_two.four_le_markingCount theta_isConnectedVacuum.1
      ⟨.inner 2 0, (inner_mem_secondTheta_iff 2 0).2 (by omega)⟩
    omega

/-- Non-example: `Â(φ)^conn` is not closed under the product. Over a ring of characteristic
zero the square of the θ-graph, the class of two disjoint θ-graphs, does not lie in
`Â(φ)^conn`: modulo the diagrams of degree above `2` it is not a combination of connected
diagrams. (The `so(3)` weight counted once for each union of components is four times the
`so(3)` weight on the square and twice on a connected diagram.)
Catalogue: qt-def-connected-part-a-conn-and-its-completion-conn. -/
theorem theta_mul_theta_notMem_completedConnectedPart [CharZero R] :
    toCompletion R Empty (RingQuot.mkAlgHom R (AlgRel R Empty) (FreeAlgebra.ι R (thetas 1)) *
      RingQuot.mkAlgHom R (AlgRel R Empty) (FreeAlgebra.ι R (thetas 1))) ∉
        completedConnectedPart R := by
  intro h
  obtain ⟨y, hy, hy1⟩ := h (2 * (thetas 1).degree + 1) (Set.mem_univ _)
  refine sub_mul_self_notMem_degreeIdeal theta_isConnectedVacuum ?_ hy
    ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).1 hy1)
  rw [← bubbleChain_one]
  exact (soThreeWeight_bubbleChain_pos 1).ne'

end ChordDiagramDashedSanity

/-! ## The truncation `A(L)/D_{>n}` of the algebra of Jacobi diagrams

The classes of diagrams in the truncation multiply by disjoint union, the class of the empty
diagram is the unit, and the class of a diagram of degree greater than `n` is zero. Over the
integers and with one label, the strut, of degree `1`, is zero in the truncation at `0`; in the
truncation at `1` it is neither zero nor the unit. The truncation at `0` is the ground ring, so
over the field with two elements it has two elements. -/

namespace DegreeTruncationSanity

variable (R : Type*) [CommRing R] (L : Type*) (n : ℕ)

end DegreeTruncationSanity
