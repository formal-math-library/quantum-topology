/-
The development of a triangulation after a 2–3 move on a bipyramid.
-/
import Canon.Lemmas.SpineCalculus.Moves.TwoThreeForward
import Canon.ThreeDIndex.Invariance.Proofs.Development
import Canon.ThreeDIndex.Invariance.Proofs.MoveTransport.TwoThree

/-!
# Developments after a 2–3 move

A development in which the two tetrahedra of a bipyramid are next to each other gives a
development of the triangulation after the move: the five points of the bipyramid are the vertices
of the three new tetrahedra, the kept tetrahedra keep theirs, and the outer sides keep their deck
transformations.

## Main definitions

* `SpineCalculus.Bipyramid.point`: the five points.
* `SpineCalculus.Bipyramid.development`: the development after the move.

## Main results

* `SpineCalculus.Bipyramid.agreesTwoThree_development`: the two developments agree across the move.
-/

noncomputable section

open Set Function Equiv
open TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus.Bipyramid

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} (B : Bipyramid T)
  {G P : Type*} [Group G] [MulAction G P] (D : Development T G P)

/-- The two tetrahedra are next to each other in the development. -/
def IsGauged : Prop :=
  D.deck (B.tet 0) (B.vertex 0 0) = 1

/-- The five points of the bipyramid, by their names. -/
def point (i : Fin 5) : P :=
  if i = 4 then D.vertex (B.tet 1) (B.vertex 1 4) else D.vertex (B.tet 0) (B.vertex 0 i)

variable {B D} (hD : B.IsGauged D)
include hD

/-- The vertices of the two tetrahedra are the points with their names. -/
theorem vertex_eq_point (j : Fin 2) (a : Fin 4) :
    D.vertex (B.tet j) a = B.point D (B.label j a) := by
  have hne : B.label j a ≠ missedOld j := Fin.succAbove_ne _ _
  have hva : B.vertex j (B.label j a) = a := B.label_injective j (B.label_vertex hne)
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · rw [point, if_neg (show B.label 0 a ≠ 4 from hne)]
    exact congrArg _ hva.symm
  · rw [point]
    split
    next h => exact congrArg _ (h ▸ hva).symm
    next h =>
      have hl : B.vertex 0 (B.label 1 a) ≠ B.vertex 0 0 := fun e => by
        have := congrArg (B.label 0) e
        rw [B.label_vertex (show B.label 1 a ≠ missedOld 0 from h),
          B.label_vertex (show (0 : Fin 5) ≠ missedOld 0 by decide)] at this
        exact hne this
      obtain ⟨hn, hg⟩ := B.glue _ (B.label_vertex (show (0 : Fin 5) ≠ missedOld 0 by decide))
      have hv := D.vertex_neighbour (B.tet 0) (B.vertex 0 0) _ hl
      rw [show D.deck (B.tet 0) (B.vertex 0 0) = 1 from hD, one_smul, hn] at hv
      refine (congrArg _ ?_).trans hv
      refine B.label_injective 1 ?_
      exact ((hg _ hl).trans (B.label_vertex h)).symm

omit hD

variable (B D)

/-- The vertices after the move. -/
def newVertex : B.NewTet → Fin 4 → P
  | .inl t => D.vertex t.1
  | .inr k => fun a => B.point D (newName k a)

/-- The deck transformation of a side after the move. -/
def faceDeck : B.NewFace × Bool → G
  | (.inl _, _) => 1
  | (.inr f, b) => D.deck (T.side (f.1, b)).1 (T.side (f.1, b)).2

variable {B D}
include hD in
/-- An outer side keeps its vertices. -/
theorem newVertex_sideTet {x : T.Tet × Fin 4}
    (hx : ∀ j, x.1 = B.tet j → ¬IsPole (B.label j x.2)) {v : Fin 4} (hv : v ≠ x.2) :
    B.newVertex D (B.sideTet x) (B.sideMap x v) = D.vertex x.1 v := by
  obtain ⟨t, a⟩ := x
  by_cases ht : t ∈ Set.range B.tet
  · obtain ⟨j, rfl⟩ := ht
    obtain hp | ⟨k, hk⟩ := isPole_or_eq_missedNew (B.label j a)
    · exact absurd hp (hx j rfl)
    obtain ⟨e1, e2⟩ := B.sideTet_tet hk
    rw [e1, e2, vertex_eq_point hD]
    show B.point D (newName k (B.outerPerm j k v)) = _
    refine congrArg _ ?_
    simp only [newName, outerPerm, Perm.mul_apply, Perm.inv_def, Equiv.apply_symm_apply,
      succAbove_apexExchange]
    exact Equiv.swap_apply_of_ne_of_ne (Fin.succAbove_ne _ _)
      fun e => hv (B.label_injective j (e.trans hk.symm))
  · obtain ⟨e1, e2⟩ := B.sideTet_keep ht a
    rw [e1, e2]
    rfl

omit [Group G] [MulAction G P] in
/-- The outer sides are not at the common triangle. -/
theorem not_isPole_of_ne_innerFace {f : T.Face} (hf : f ≠ B.innerFace) (b : Bool) :
    ∀ j, (T.side (f, b)).1 = B.tet j → ¬IsPole (B.label j (T.side (f, b)).2) := by
  intro j hj hp
  have hne : B.label j (T.side (f, b)).2 ≠ missedOld j := Fin.succAbove_ne _ _
  have hva : B.vertex j (B.label j (T.side (f, b)).2) = (T.side (f, b)).2 :=
    B.label_injective j (B.label_vertex hne)
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · have h0 : B.label 0 (T.side (f, b)).2 = 0 := hp.resolve_right hne
    have : T.side (f, b) = (B.tet 0, B.vertex 0 0) := Prod.ext hj (hva.symm.trans (congrArg _ h0))
    exact hf (by rw [innerFace, ← this, Equiv.symm_apply_apply])
  · have h4 : B.label 1 (T.side (f, b)).2 = 4 := hp.resolve_left hne
    have : T.side (f, b) = (B.tet 1, B.vertex 1 4) := Prod.ext hj (hva.symm.trans (congrArg _ h4))
    rw [← B.neighbourSide_inner] at this
    exact hf (congrArg Prod.fst (T.side.injective this))

include hD
variable (hT : ∀ t a, T.ideal t a)

/-- **The development after the move.** -/
def development : Development (B.subdivide hT) G P where
  vertex := B.newVertex D
  deck t a := B.faceDeck D (B.newSide.symm (t, a))
  deck_neighbour t a := by
    obtain ⟨⟨z, b⟩, he⟩ := B.newSide.surjective (t, a)
    obtain rfl : (B.newSide (z, b)).1 = t := congrArg Prod.fst he
    obtain rfl : (B.newSide (z, b)).2 = a := congrArg Prod.snd he
    have h1 : (B.subdivide hT).neighbourSide (B.newSide (z, b)).1 (B.newSide (z, b)).2 =
        B.newSide (z, !b) := (B.pattern_neighbourSide z b).1
    rw [h1, Prod.mk.eta, Prod.mk.eta, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rcases z with i | f
    · simp [faceDeck]
    · simp only [faceDeck]
      rw [← D.deck_neighbour]
      cases b
      · rw [T.neighbourSide_side_false]; rfl
      · rw [T.neighbourSide_side_true]; rfl
  vertex_neighbour t a v hv := by
    obtain ⟨⟨z, b⟩, he⟩ := B.newSide.surjective (t, a)
    obtain rfl : (B.newSide (z, b)).1 = t := congrArg Prod.fst he
    obtain rfl : (B.newSide (z, b)).2 = a := congrArg Prod.snd he
    obtain ⟨h1, h2⟩ := B.pattern_neighbourSide z b
    rw [show (B.subdivide hT).neighbourSide (B.newSide (z, b)).1 (B.newSide (z, b)).2 =
      B.newSide (z, !b) from h1, Prod.mk.eta, Equiv.symm_apply_apply,
      show (B.subdivide hT).gluingPerm (B.newSide (z, b)).1 (B.newSide (z, b)).2 = _ from h2]
    rcases z with i | ⟨f, hf⟩
    · simp only [faceDeck, one_smul]
      cases b
      · show B.newVertex D (.inr (i + 1)) (innerPerm i (i + 1) v) = B.point D (newName i v)
        refine congrArg (B.point D) ?_
        have hv' : v ≠ newPlace i (missedNew (i + 1)) := hv
        exact ((innerPerm_spec i (i + 1) (add_one_ne i)).2.2.2 _
          (by simp [newName, newPlace, succAbove_placeBeside _ _
            (missedNew_injective.ne (add_one_ne i).symm)])).2 v hv'
      · show B.newVertex D (.inr i) ((innerPerm i (i + 1)).symm v) = B.point D (newName (i + 1) v)
        refine congrArg (B.point D) ?_
        rw [(innerPerm_spec i (i + 1) (add_one_ne i)).2.2.1]
        have hv' : v ≠ newPlace (i + 1) (missedNew i) := hv
        exact ((innerPerm_spec (i + 1) i (add_one_ne i).symm).2.2.2 _
          (by simp [newName, newPlace, succAbove_placeBeside _ _
            (missedNew_injective.ne (add_one_ne i))])).2 v hv'
    · set x := T.side (f, b) with hx
      set y := T.side (f, !b)
      have hxy : T.neighbourSide x.1 x.2 = y := by
        cases b
        · exact T.neighbourSide_side_false f
        · exact T.neighbourSide_side_true f
      have hg : (if b then (B.newPerm (.inr ⟨f, hf⟩)).symm else B.newPerm (.inr ⟨f, hf⟩)) =
          B.sideMap y * T.gluingPerm x.1 x.2 * (B.sideMap x)⁻¹ := by
        cases b
        · simp only [hx, y, newPerm, T.gluingPerm_side_false]; rfl
        · simp only [hx, y, newPerm, T.gluingPerm_side_true, if_true, ← Perm.inv_def, mul_inv_rev,
            inv_inv, mul_assoc]
          rfl
      have hside : ∀ b' : Bool, B.newSide (.inr ⟨f, hf⟩, b') =
          (B.sideTet (T.side (f, b')), B.sideMap (T.side (f, b')) (T.side (f, b')).2) :=
        fun _ => rfl
      rw [hg, hside, hside]
      rw [hside] at hv
      obtain ⟨u, rfl⟩ := (B.sideMap x).surjective v
      have hu : u ≠ x.2 := fun e => hv (e ▸ rfl)
      simp only [faceDeck, Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply]
      rw [newVertex_sideTet hD (not_isPole_of_ne_innerFace hf b) hu,
        newVertex_sideTet hD (not_isPole_of_ne_innerFace hf !b),
        ← D.vertex_neighbour x.1 x.2 u hu, hxy]
      rw [show (T.side (f, !b)).2 = T.gluingPerm x.1 x.2 x.2 by rw [T.gluingPerm_apply_self, hxy]]
      exact (T.gluingPerm x.1 x.2).injective.ne hu

/-- The deck transformations at the outer sides are those before the move. -/
theorem development_deck_sideTet {x : T.Tet × Fin 4}
    (hx : ∀ j, x.1 = B.tet j → ¬IsPole (B.label j x.2)) :
    (development hD hT).deck (B.sideTet x) (B.sideMap x x.2) = D.deck x.1 x.2 := by
  obtain ⟨⟨f, b⟩, rfl⟩ := T.side.surjective x
  have hf : f ≠ B.innerFace := by simpa using B.face_ne_innerFace hx
  show B.faceDeck D (B.newSide.symm (B.newSide (.inr ⟨f, hf⟩, b))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- The deck transformations between the new tetrahedra are trivial. -/
theorem development_deck_inner {k l : Fin 3} (hkl : k ≠ l) :
    (development hD hT).deck (.inr k) (newPlace k (missedNew l)) = 1 := by
  obtain rfl | rfl : l = k + 1 ∨ k = l + 1 := by revert hkl; revert k l; decide
  · show B.faceDeck D (B.newSide.symm (B.newSide (.inl k, false))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  · show B.faceDeck D (B.newSide.symm (B.newSide (.inl l, true))) = _
    rw [Equiv.symm_apply_apply]
    rfl

/-- **The developments before and after the move agree across it.** -/
theorem agreesTwoThree_development :
    MoveTransport.AgreesTwoThree (B.twoThreeMove hT) D (development hD hT) where
  vertex := by
    rintro ⟨t, a⟩ x' σ (⟨ht, rfl, rfl⟩ | ⟨j, k, hj, -, hk, -, -, hv⟩) v hv'
    · rfl
    · obtain rfl : t = B.tet j := hj
      rw [hk, vertex_eq_point hD]
      exact congrArg (B.point D) (hv v hv')
  deck := by
    rintro ⟨t, a⟩ ⟨t', a'⟩ σ (⟨ht, he, -⟩ | ⟨j, k, hj, hl, hk, hl', -, -⟩)
    · rw [he]
      obtain ⟨e1, e2⟩ := B.sideTet_keep ht a
      have := development_deck_sideTet hD hT (x := (t, a)) fun j hj => absurd ⟨j, hj.symm⟩ ht
      rwa [e1, e2] at this
    · obtain rfl : t = B.tet j := hj
      obtain rfl : t' = .inr k := hk
      obtain ⟨e1, e2⟩ := B.sideTet_tet hl
      have := development_deck_sideTet hD hT (x := (B.tet j, a)) fun i hi => by
        obtain rfl : j = i := B.tet_injective hi
        rw [show B.label j a = missedNew k from hl]
        exact missedNew_not_isPole k
      rw [e1, e2] at this
      rwa [show B.outerPerm j k a = a' from (newOrder k).injective
        (Fin.succAbove_right_injective (p := missedNew k) (Eq.trans (by
          simp only [outerPerm, Perm.mul_apply, Perm.inv_def, Equiv.apply_symm_apply,
            succAbove_apexExchange]
          rw [show (missedOld j).succAbove (B.order j a) = missedNew k from hl,
            Equiv.swap_apply_right]) hl'.symm))] at this
  deck_old a ha := by
    obtain rfl : a = B.vertex 0 0 := B.label_injective 0
      (ha.trans (B.label_vertex (show (0 : Fin 5) ≠ missedOld 0 by decide)).symm)
    exact hD
  deck_new k l hkl a ha := by
    obtain rfl : a = newPlace k (missedNew l) := ((innerPerm_spec k l hkl).2.2.2 a ha).1
    exact development_deck_inner hD hT hkl

end SpineCalculus.Bipyramid

end
