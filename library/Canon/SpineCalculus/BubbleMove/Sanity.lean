/-
Tests of the bubble move.
-/
import Canon.Lemmas.SpineCalculus.BubbleModels
import Canon.Lemmas.SpineCalculus.BubbleMoveSpace
import Canon.Lemmas.SpineCalculus.Derived.PairedGluing
import Canon.Lemmas.SpineCalculus.Moves.Bubble.Triangulation
import Canon.Lemmas.ThreeDIndex.EdgeLift
import Canon.Lemmas.ThreeDIndex.Models
import Canon.Lemmas.TuraevViro.GluedTetrahedra
import Canon.SpineCalculus.BubbleMove
import Canon.ThreeDIndex.CuspTriangulation

/-!
# Tests: the bubble move

* The double of a tetrahedron, and the twisted one, have bubble moves to four tetrahedra; every
  quasi-regular triangulation has one at each side of each of its faces, and so has a face both
  sides of which lie in one tetrahedron. Signs that orient a gluing extend over the bubble.
* A bubble move adds two tetrahedra and exactly one vertex: the old vertices stay distinct and
  the centre is none of them, while every vertex is old or the centre.
* A path through the bubble glues as the old face did, and on pairings of faces the move is
  `TetrahedralGluing.IsMove02`.
* A bubble move of a quasi-regular triangulation keeps the space up to homeomorphism.
* No bubble move leaves the number of tetrahedra, makes the centre ideal or changes the ideal
  status of an old vertex, and none leads to a gluing in which the centre leaks into the face or
  an old face is glued anew. Ideal old vertices stay ideal.
-/

noncomputable section

open Equiv TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus.BubbleMoveSanity

open BubbleModels

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {T : GluedTetrahedra M}
  {T' : GluedTetrahedra M'}

/-- The bubble move on the double of a tetrahedron. -/
abbrev sphereMove : BubbleMove doubleSphere bubbledSphere where
  pillow := ![2, 3]
  pillow_injective := by decide
  keep := oldTetrahedra
  label _ := 1
  outerSide := (false, 3)
  outerMap := 1
  outerMap_apex := rfl
  glue_inner := by decide +kernel
  glue_first := by decide +kernel
  glue_second := by decide +kernel
  glue_keep := by decide +kernel
  ideal_keep _ _ := Iff.rfl
  ideal_centre := id

/-- The bubble move on the twisted face. -/
abbrev twistedMove : BubbleMove twistedSphere bubbledTwisted where
  pillow := ![2, 3]
  pillow_injective := by decide
  keep := oldTetrahedra
  label _ := 1
  outerSide := (false, 3)
  outerMap := 1
  outerMap_apex := rfl
  glue_inner := by decide +kernel
  glue_first := by decide +kernel
  glue_second := by decide +kernel
  glue_keep := by decide +kernel
  ideal_keep _ _ := Iff.rfl
  ideal_centre := id

theorem nonempty_bubbleMove : Nonempty (BubbleMove doubleSphere bubbledSphere) ∧
    Nonempty (BubbleMove twistedSphere bubbledTwisted) :=
  ⟨⟨sphereMove⟩, ⟨twistedMove⟩⟩

/-- In a Hausdorff space a quasi-regular triangulation has a bubble move at each face, from
either of its sides. -/
theorem exists_bubbleMove {X : Type} [TopologicalSpace X] [T2Space X] {S : GluedTetrahedra X}
    (hS : S.IsQuasiRegular) (f : S.Face) (b : Bool) :
    ∃ (S' : GluedTetrahedra X) (m : BubbleMove S S'), m.outerSide = S.side (f, b) :=
  ⟨bubbleTri hS f, bubbleMove hS f b (swap 3 (S.side (f, b)).2) (swap_apply_left _ _), rfl⟩

/-- Every bubble move of a quasi-regular triangulation of a Hausdorff space gives a space
homeomorphic to the old one. -/
theorem nonempty_homeomorph_bubbleMove [T2Space M] (m : BubbleMove T T')
    (hT : T.IsQuasiRegular) : Nonempty (M ≃ₜ M') :=
  m.nonempty_homeomorph hT

/-- A face both sides of which lie in one tetrahedron has a bubble move too. -/
theorem exists_bubbleMove_rotated : ∃ m : BubbleMove rotatedTetrahedron bubbledRotated,
    (rotatedTetrahedron.neighbourSide m.outerSide.1 m.outerSide.2).1 = m.outerSide.1 :=
  ⟨{  pillow := ![1, 2]
      pillow_injective := by decide
      keep := rotatedOld
      label := ![swap 0 3, Equiv.addRight 1 * swap 0 3]
      outerSide := ((), 0)
      outerMap := swap 0 3
      outerMap_apex := rfl
      glue_inner := by decide +kernel
      glue_first := by decide +kernel
      glue_second := by decide +kernel
      glue_keep := by unfold rotatedTetrahedron; decide +kernel
      ideal_keep := fun _ _ => Iff.rfl
      ideal_centre := id }, rfl⟩

/-- Ideal vertices stay ideal, and the new vertex among them is material. -/
theorem nonempty_bubbleMove_ideal : Nonempty (BubbleMove idealDouble idealOld) :=
  ⟨{  pillow := ![2, 3]
      pillow_injective := by decide
      keep := oldTetrahedra
      label := fun _ => 1
      outerSide := (false, 3)
      outerMap := 1
      outerMap_apex := rfl
      glue_inner := by decide +kernel
      glue_first := by decide +kernel
      glue_second := by decide +kernel
      glue_keep := by decide +kernel
      ideal_keep := by
        show ∀ (t : Bool) (a : Fin 4), ¬(2 ≤ (oldTetrahedra t).1 ∧ a = 3) ↔ True
        decide
      ideal_centre := fun h => h ⟨by decide, rfl⟩ }⟩

/-- No bubble move makes ideal vertices material. -/
theorem isEmpty_bubbleMove_materialOld : IsEmpty (BubbleMove idealDouble bubbledSphere) :=
  ⟨fun m => (m.ideal_keep false 0).2 trivial⟩

/-- An oriented gluing stays oriented: signs of the tetrahedra which every gluing map reverses
extend over a bubble. -/
theorem exists_orientation (m : BubbleMove T T') (ε : T.Tet → ℤˣ)
    (hε : ∀ t a, Perm.sign (T.gluingPerm t a) = -(ε t * ε (T.neighbourSide t a).1)) :
    ∃ ε' : T'.Tet → ℤˣ, (∀ t, ε' (m.keep t).1 = ε t) ∧
      ∀ t a, Perm.sign (T'.gluingPerm t a) = -(ε' t * ε' (T'.neighbourSide t a).1) := by
  classical
  let u := T.neighbourSide m.outerSide.1 m.outerSide.2
  let c : Fin 2 → ℤˣ := fun i => Perm.sign (m.label i) * Perm.sign m.outerMap *
    -(if i = 0 then ε m.outerSide.1 else -ε m.outerSide.1)
  let ε' : T'.Tet → ℤˣ := fun s =>
    if h : ∃ i, m.pillow i = s then c h.choose
    else ε (m.keep.symm ⟨s, fun ⟨i, hi⟩ => h ⟨i, hi⟩⟩)
  have hp : ∀ i, ε' (m.pillow i) = c i := fun i => by
    have h : ∃ j, m.pillow j = m.pillow i := ⟨i, rfl⟩
    simp only [ε', dif_pos h, m.pillow_injective h.choose_spec]
  have hk : ∀ t, ε' (m.keep t).1 = ε t := fun t => by
    have h : ¬∃ i, m.pillow i = (m.keep t).1 := fun ⟨i, hi⟩ => (m.keep t).2 ⟨i, hi⟩
    simp only [ε', dif_neg h, Subtype.coe_eta, Equiv.symm_apply_apply]
  let good : T'.Tet × Fin 4 → Prop := fun s =>
    Perm.sign (T'.gluingPerm s.1 s.2) = -(ε' s.1 * ε' (T'.neighbourSide s.1 s.2).1)
  have back : ∀ s, good s → good (T'.neighbourSide s.1 s.2) := by
    intro s hs
    show Perm.sign _ = _
    rw [T'.gluingPerm_neighbourSide, T'.neighbourSide_neighbourSide, Perm.sign_symm, mul_comm]
    exact hs
  have key : ∀ t b, (t, b) = m.outerSide → Perm.sign (T.gluingPerm t b) = -(ε t * ε u.1) := by
    rintro t b h
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    exact hε _ _
  have first : good ((m.keep m.outerSide.1).1, m.outerSide.2) := by
    show Perm.sign _ = _
    rw [(m.glue_first).1, (m.glue_first).2, hp, hk]
    rcases Int.units_eq_one_or (ε m.outerSide.1) with e | e <;>
      rcases Int.units_eq_one_or (Perm.sign m.outerMap) with e' | e' <;>
      simp [c, e, e']
  have second : good ((m.keep u.1).1, u.2) := by
    show Perm.sign _ = _
    rw [(m.glue_second).1, (m.glue_second).2, hp, hk, map_mul, map_mul, map_inv, map_inv,
      key _ _ rfl]
    rcases Int.units_eq_one_or (ε m.outerSide.1) with e | e <;>
      rcases Int.units_eq_one_or (ε u.1) with e'' | e'' <;>
      rcases Int.units_eq_one_or (Perm.sign m.outerMap) with e' | e' <;>
      simp [c, e, e', e'']
  have inner : ∀ o : Fin 4, o ≠ 3 → good (m.pillow 0, m.label 0 o) := fun o ho => by
    show Perm.sign _ = _
    rw [(m.glue_inner o ho).1, (m.glue_inner o ho).2, hp, hp]
    rcases Int.units_eq_one_or (ε m.outerSide.1) with e | e <;>
      rcases Int.units_eq_one_or (Perm.sign (m.label 0)) with e₀ | e₀ <;>
      rcases Int.units_eq_one_or (Perm.sign (m.label 1)) with e₁ | e₁ <;>
      rcases Int.units_eq_one_or (Perm.sign m.outerMap) with e' | e' <;>
      simp [c, e, e', e₀, e₁]
  refine ⟨ε', hk, fun s b => ?_⟩
  by_cases h : ∃ i, m.pillow i = s
  · obtain ⟨i, rfl⟩ := h
    obtain ⟨o, rfl⟩ := (m.label i).surjective b
    by_cases ho : o = 3
    · subst ho
      fin_cases i
      · have := back _ first
        rwa [(m.glue_first).1] at this
      · have := back _ second
        rwa [(m.glue_second).1] at this
    · fin_cases i
      · exact inner o ho
      · have := back _ (inner o ho)
        rwa [(m.glue_inner o ho).1] at this
  · obtain ⟨t, rfl⟩ : ∃ t, (m.keep t).1 = s :=
      ⟨m.keep.symm ⟨s, fun ⟨i, hi⟩ => h ⟨i, hi⟩⟩, by simp⟩
    by_cases h1 : (t, b) = m.outerSide
    · simpa [good, ← h1] using first
    by_cases h2 : (t, b) = u
    · simpa [good, ← h2] using second
    rw [(m.glue_keep t b h1 h2).1, (m.glue_keep t b h1 h2).2, hk, hk]
    exact hε t b

/-- A bubble move adds two tetrahedra. -/
theorem card_tet_bubbleMove {M M' : Type} [TopologicalSpace M] [TopologicalSpace M']
    {T : GluedTetrahedra M} {T' : GluedTetrahedra M'} (m : BubbleMove T T') :
    Fintype.card T'.Tet = Fintype.card T.Tet + 2 := by
  classical
  have h := Fintype.card_congr
    ((Equiv.ofInjective _ m.pillow_injective).sumCongr m.keep |>.trans
      (Equiv.sumCompl fun t => t ∈ Set.range m.pillow))
  simp only [Fintype.card_sum, Fintype.card_fin] at h
  omega

theorem isEmpty_bubbleMove_self : IsEmpty (BubbleMove doubleSphere doubleSphere) :=
  ⟨fun m => absurd (card_tet_bubbleMove m) (by decide)⟩

/-- A bubble move adds one vertex: it has a retraction of the vertices after it onto those
before, defined off the centre, which inverts the passage of old vertices. -/
theorem exists_retraction (m : BubbleMove T T') :
    ∃ P : T'.Cusp → Option T.Cusp,
      (∀ t a, P (T'.cuspAt (m.keep t).1 a) = some (T.cuspAt t a)) ∧
        P (T'.cuspAt (m.pillow 0) (m.label 0 3)) = none := by
  classical
  let pill : Fin 2 → Fin 4 → Option T.Cusp := fun i a =>
    if (m.label i).symm a = 3 then none
    else some (T.cuspAt m.outerSide.1 (m.outerMap ((m.label i).symm a)))
  let p : T'.Tet × Fin 4 → Option T.Cusp := fun x =>
    if h : ∃ i, m.pillow i = x.1 then pill h.choose x.2
    else some (T.cuspAt (m.keep.symm ⟨x.1, fun ⟨i, hi⟩ => h ⟨i, hi⟩⟩) x.2)
  have hp : ∀ i a, p (m.pillow i, a) = pill i a := fun i a => by
    have h : ∃ j, m.pillow j = m.pillow i := ⟨i, rfl⟩
    simp only [p, dif_pos h, m.pillow_injective h.choose_spec]
  have hk : ∀ t a, p ((m.keep t).1, a) = some (T.cuspAt t a) := fun t a => by
    have h : ¬∃ i, m.pillow i = (m.keep t).1 := fun ⟨i, hi⟩ => (m.keep t).2 ⟨i, hi⟩
    simp only [p, dif_neg h, Subtype.coe_eta, Equiv.symm_apply_apply]
  let G := T.gluingPerm m.outerSide.1 m.outerSide.2
  let u := T.neighbourSide m.outerSide.1 m.outerSide.2
  have hG : ∀ a, a ≠ m.outerSide.2 → T.cuspAt u.1 (G a) = T.cuspAt m.outerSide.1 a :=
    fun a ha => cuspAt_neighbourSide (T := T) ha
  let glued : T'.Tet × Fin 4 → Prop := fun s => ∀ a, a ≠ s.2 →
    p ((T'.neighbourSide s.1 s.2).1, T'.gluingPerm s.1 s.2 a) = p (s.1, a)
  have back : ∀ s, glued s → glued (T'.neighbourSide s.1 s.2) := by
    intro s hs a ha
    rw [T'.neighbourSide_neighbourSide, T'.gluingPerm_neighbourSide]
    have := hs ((T'.gluingPerm s.1 s.2).symm a) fun e => ha
      (((Equiv.symm_apply_eq _).1 e).trans (T'.gluingPerm_apply_self s.1 s.2))
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  have first : glued ((m.keep m.outerSide.1).1, m.outerSide.2) := fun a ha => by
    rw [(m.glue_first).1, (m.glue_first).2, hp, hk]
    have h3 : (m.outerMap).symm a ≠ 3 := fun e => ha
      (((Equiv.symm_apply_eq _).1 e).trans m.outerMap_apex)
    simp [pill, Perm.mul_apply, Perm.inv_def, h3]
  have second : glued ((m.keep u.1).1, u.2) := fun a ha => by
    rw [(m.glue_second).1, (m.glue_second).2, hp, hk]
    have ha' : G.symm a ≠ m.outerSide.2 := fun e => ha
      (((Equiv.symm_apply_eq _).1 e).trans (T.gluingPerm_apply_self _ _))
    have h3 : (m.outerMap).symm (G.symm a) ≠ 3 := fun e => ha'
      (((Equiv.symm_apply_eq _).1 e).trans m.outerMap_apex)
    have := hG (G.symm a) ha'
    rw [Equiv.apply_symm_apply] at this
    simp [pill, Perm.mul_apply, Perm.inv_def, h3, this, G]
  have inner : ∀ o : Fin 4, o ≠ 3 → glued (m.pillow 0, m.label 0 o) := fun o ho a _ => by
    rw [(m.glue_inner o ho).1, (m.glue_inner o ho).2, hp, hp]
    simp [pill, Perm.mul_apply, Perm.inv_def]
  have all : ∀ s, glued s := by
    rintro ⟨t, b⟩
    by_cases h : ∃ i, m.pillow i = t
    · obtain ⟨i, rfl⟩ := h
      obtain ⟨o, rfl⟩ := (m.label i).surjective b
      by_cases ho : o = 3
      · subst ho
        fin_cases i
        · have := back _ first
          rwa [(m.glue_first).1] at this
        · have := back _ second
          rwa [(m.glue_second).1] at this
      · fin_cases i
        · exact inner o ho
        · have := back _ (inner o ho)
          rwa [(m.glue_inner o ho).1] at this
    · obtain ⟨t, rfl⟩ : ∃ s, (m.keep s).1 = t :=
        ⟨m.keep.symm ⟨t, fun ⟨i, hi⟩ => h ⟨i, hi⟩⟩, by simp⟩
      by_cases h1 : (t, b) = m.outerSide
      · simpa [← h1] using first
      by_cases h2 : (t, b) = u
      · simpa [← h2] using second
      intro a ha
      rw [(m.glue_keep t b h1 h2).1, (m.glue_keep t b h1 h2).2, hk, hk]
      exact congrArg some (cuspAt_neighbourSide (T := T) ha)
  refine ⟨Quot.lift p ?_, hk, ?_⟩
  · rintro ⟨t, a⟩ ⟨t', a'⟩ ⟨f, ht, ha, hy⟩
    obtain rfl : t = (T'.side (f, false)).1 := ht
    have := all (T'.side (f, false)) a ha
    rw [T'.neighbourSide_side_false, T'.gluingPerm_side_false] at this
    rw [hy]
    exact this.symm
  · show p _ = none
    rw [hp]
    simp [pill]

/-- The old vertices stay distinct and the centre is none of them. -/
theorem old_vertices_bubbleMove (m : BubbleMove T T') :
    (∀ t a t' a', T'.cuspAt (m.keep t).1 a = T'.cuspAt (m.keep t').1 a' →
        T.cuspAt t a = T.cuspAt t' a') ∧
      ∀ t a, T'.cuspAt (m.pillow 0) (m.label 0 3) ≠ T'.cuspAt (m.keep t).1 a := by
  obtain ⟨P, hk, h0⟩ := exists_retraction m
  refine ⟨fun t a t' a' h => Option.some_injective _ (by rw [← hk, h, hk]), fun t a h => ?_⟩
  rw [h, hk] at h0
  exact Option.some_ne_none _ h0

/-- Every vertex of a new tetrahedron but the centre is a vertex of the face. -/
theorem cuspAt_pillow (m : BubbleMove T T') (v : Fin 4) (hv : v ≠ 3) :
    T'.cuspAt (m.pillow 0) (m.label 0 v) = T'.cuspAt (m.keep m.outerSide.1).1 (m.outerMap v) := by
  have h := cuspAt_neighbourSide (T := T') (t := (m.keep m.outerSide.1).1) (a := m.outerMap v)
    (b := m.outerSide.2) fun e => hv (m.outerMap.injective (e.trans m.outerMap_apex.symm))
  rw [(m.glue_first).1, (m.glue_first).2] at h
  simpa [Perm.mul_apply, Perm.inv_def] using h

/-- A bubble move adds exactly one vertex. -/
theorem card_cusp_bubbleMove {M M' : Type} [TopologicalSpace M] [TopologicalSpace M']
    {T : GluedTetrahedra M} {T' : GluedTetrahedra M'} (m : BubbleMove T T') :
    Fintype.card T'.Cusp = Fintype.card T.Cusp + 1 := by
  classical
  obtain ⟨P, hk, h0⟩ := exists_retraction m
  have hsurj : ∀ x : T'.Cusp,
      x = T'.cuspAt (m.pillow 0) (m.label 0 3) ∨ ∃ t a, x = T'.cuspAt (m.keep t).1 a := by
    intro x
    induction x using Quot.ind with
    | mk x =>
    obtain ⟨t, a⟩ := x
    show T'.cuspAt t a = _ ∨ _
    by_cases h : ∃ i, m.pillow i = t
    · obtain ⟨i, rfl⟩ := h
      obtain ⟨v, rfl⟩ := (m.label i).surjective a
      obtain ⟨o, ho, hov⟩ := (by decide : ∀ v : Fin 4, ∃ o, o ≠ 3 ∧ o ≠ v) v
      have across : T'.cuspAt (m.pillow 1) (m.label 1 v) = T'.cuspAt (m.pillow 0) (m.label 0 v) := by
        have h := cuspAt_neighbourSide (T := T') (t := m.pillow 0) (a := m.label 0 v)
          (b := m.label 0 o) ((m.label 0).injective.ne hov.symm)
        rw [(m.glue_inner o ho).1, (m.glue_inner o ho).2] at h
        simpa [Perm.mul_apply, Perm.inv_def] using h
      rcases eq_or_ne v 3 with rfl | hv
      · left
        fin_cases i
        exacts [rfl, across]
      · right
        refine ⟨_, _, Eq.trans ?_ (cuspAt_pillow m v hv)⟩
        fin_cases i
        exacts [rfl, across]
    · obtain ⟨s, rfl⟩ : ∃ s, (m.keep s).1 = t :=
        ⟨m.keep.symm ⟨t, fun ⟨i, hi⟩ => h ⟨i, hi⟩⟩, by simp⟩
      exact Or.inr ⟨s, a, rfl⟩
  have hP : Function.Bijective P := by
    refine ⟨fun x y h => ?_, fun o => ?_⟩
    · rcases hsurj x with rfl | ⟨t, a, rfl⟩ <;> rcases hsurj y with rfl | ⟨t', a', rfl⟩
      · rfl
      · simp [h0, hk] at h
      · simp [h0, hk] at h
      · rw [hk, hk] at h
        have key : ∀ x y : T.Tet × Fin 4, Relation.EqvGen T.VertexStep x y →
            T'.cuspAt (m.keep x.1).1 x.2 = T'.cuspAt (m.keep y.1).1 y.2 := by
          intro x y e
          induction e with
          | rel x y hxy =>
            obtain ⟨f, hf, hne, rfl⟩ := hxy
            obtain ⟨x1, a⟩ := x
            obtain rfl : x1 = (T.side (f, false)).1 := hf
            dsimp only at hne ⊢
            let u := T.neighbourSide m.outerSide.1 m.outerSide.2
            have across : ∀ b, b ≠ m.outerSide.2 → T'.cuspAt (m.keep m.outerSide.1).1 b =
                T'.cuspAt (m.keep u.1).1 (T.gluingPerm m.outerSide.1 m.outerSide.2 b) := by
              intro b hb
              obtain ⟨v, rfl⟩ := m.outerMap.surjective b
              have hv : v ≠ 3 := fun e => hb (e ▸ m.outerMap_apex)
              obtain ⟨o, ho, hov⟩ := (by decide : ∀ v : Fin 4, ∃ o, o ≠ 3 ∧ o ≠ v) v
              have h1 := cuspAt_neighbourSide (T := T') (t := m.pillow 0) (a := m.label 0 v)
                (b := m.label 0 o) ((m.label 0).injective.ne hov.symm)
              rw [(m.glue_inner o ho).1, (m.glue_inner o ho).2] at h1
              have h2 := cuspAt_neighbourSide (T := T') (t := (m.keep u.1).1)
                (a := T.gluingPerm m.outerSide.1 m.outerSide.2 (m.outerMap v)) (b := u.2) fun e =>
                  hb ((T.gluingPerm m.outerSide.1 m.outerSide.2).injective
                    (e.trans (T.gluingPerm_apply_self _ _).symm))
              rw [(m.glue_second).1, (m.glue_second).2] at h2
              simp [Perm.mul_apply, Perm.inv_def] at h1 h2
              rw [← cuspAt_pillow m v hv, ← h1, h2]
            by_cases h1 : T.side (f, false) = m.outerSide
            · have := across a (h1 ▸ hne)
              simp only [u, ← h1, T.neighbourSide_side_false, T.gluingPerm_side_false] at this
              exact this
            by_cases h2 : T.side (f, false) = u
            · have hu : T.side (f, true) = m.outerSide := by
                rw [← T.neighbourSide_side_false f, h2, T.neighbourSide_neighbourSide]
              have h3 := across (T.perm f a) (by
                rw [← hu, ← T.perm_apex f]
                exact (T.perm f).injective.ne hne)
              simp only [u, ← hu, T.neighbourSide_side_true, T.gluingPerm_side_true,
                Equiv.symm_apply_apply] at h3
              exact h3.symm
            have h3 := cuspAt_neighbourSide (T := T') (t := (m.keep (T.side (f, false)).1).1)
              (b := (T.side (f, false)).2) hne
            obtain ⟨g1, g2⟩ := m.glue_keep (T.side (f, false)).1 (T.side (f, false)).2 h1 h2
            rw [g1, g2, T.neighbourSide_side_false, T.gluingPerm_side_false] at h3
            exact h3.symm
          | refl => rfl
          | symm x y _ ih => exact ih.symm
          | trans x y z _ _ ih ih' => exact ih.trans ih'
        exact key (t, a) (t', a') (Quot.eqvGen_exact (Option.some_injective _ h))
    · cases o with
      | none => exact ⟨_, h0⟩
      | some x =>
        obtain ⟨⟨t, a⟩, rfl⟩ := Quot.exists_rep x
        exact ⟨_, hk t a⟩
  rw [Fintype.card_of_bijective hP, Fintype.card_option]

/-- The vertices of the double. -/
def doubleVertices : doubleSphere.Cusp ≃ Fin 4 :=
  IndexExamples.quotEquiv (fun x => x.2) (by unfold GluedTetrahedra.VertexStep; decide +kernel)
    (fun v => (false, v)) (fun x => if x.1 then 1 else 0)
    (by unfold GluedTetrahedra.VertexStep; decide +kernel) (by decide)

/-- The vertices when the centre leaks into the face. -/
def leakingVertices : leakingBubble.Cusp ≃ Fin 4 :=
  IndexExamples.quotEquiv (fun x => if 2 ≤ x.1 ∧ x.2 = 3 then 0 else x.2)
    (by unfold GluedTetrahedra.VertexStep; decide +kernel) (fun v => ((0 : Fin 4), v))
    (fun x => ![![0, 0, 0, 0], ![1, 1, 1, 1], ![1, 1, 1, 3], ![2, 2, 2, 2]] x.1 x.2)
    (by unfold GluedTetrahedra.VertexStep; decide +kernel) (by decide)

/-- The vertices when an old face is glued anew. -/
def regluedVertices : regluedBubble.Cusp ≃ Fin 4 :=
  IndexExamples.quotEquiv
    (fun x => if 2 ≤ x.1 ∧ x.2 = 3 then (3 : Fin 4) else ![0, 1, 1, 2] x.2)
    (by unfold GluedTetrahedra.VertexStep; decide +kernel)
    ![((0 : Fin 4), 0), (0, 1), (0, 3), (2, 3)]
    (fun x => ![![0, 0, 2, 0], ![1, 1, 1, 1], ![1, 1, 3, 0], ![2, 2, 2, 1]] x.1 x.2)
    (by unfold GluedTetrahedra.VertexStep; decide +kernel) (by decide)

/-- Gluings with a leaking centre or a reglued old face do not come from a bubble move. -/
theorem isEmpty_bubbleMove_falseBubbles :
    IsEmpty (BubbleMove doubleSphere leakingBubble) ∧
      IsEmpty (BubbleMove doubleSphere regluedBubble) := by
  refine ⟨⟨fun m => ?_⟩, ⟨fun m => ?_⟩⟩ <;>
  · have h := card_cusp_bubbleMove m
    first
    | rw [Fintype.card_congr leakingVertices, Fintype.card_congr doubleVertices] at h
      exact absurd h (by decide)
    | rw [Fintype.card_congr regluedVertices, Fintype.card_congr doubleVertices] at h
      exact absurd h (by decide)

/-- Through the bubble the face is glued as before. -/
theorem gluingPerm_through_bubble {M M' : Type} [TopologicalSpace M] [TopologicalSpace M']
    {T : GluedTetrahedra M} {T' : GluedTetrahedra M'} (m : BubbleMove T T') (o : Fin 4)
    (ho : o ≠ 3) :
    (T'.gluingPerm (m.keep (T.neighbourSide m.outerSide.1 m.outerSide.2).1).1
          (T.neighbourSide m.outerSide.1 m.outerSide.2).2)⁻¹ *
        T'.gluingPerm (m.pillow 0) (m.label 0 o) *
        T'.gluingPerm (m.keep m.outerSide.1).1 m.outerSide.2 =
      T.gluingPerm m.outerSide.1 m.outerSide.2 := by
  rw [(m.glue_first).2, (m.glue_second).2, (m.glue_inner o ho).2]
  group

/-- The new vertex is not ideal. -/
theorem isEmpty_bubbleMove_idealCentre : IsEmpty (BubbleMove doubleSphere idealCentre) := by
  refine ⟨fun m => ?_⟩
  have hk : ∀ s, (m.keep s).1 < 2 := fun s => by
    by_contra h
    exact (m.ideal_keep s 3).1 ⟨not_lt.1 h, rfl⟩
  have h2 : 2 ≤ m.pillow 0 := by
    by_contra h
    obtain ⟨s, hs⟩ : ∃ s, (m.keep s).1 = m.pillow 0 := by
      have key : ∀ x y z : Fin 4, x < 2 → y < 2 → x ≠ y → z < 2 → z = x ∨ z = y := by decide
      rcases key _ _ _ (hk false) (hk true)
          (fun e => by simpa using m.keep.injective (Subtype.ext e)) (not_le.1 h) with e | e
      exacts [⟨false, e.symm⟩, ⟨true, e.symm⟩]
    exact (m.keep s).2 ⟨0, hs.symm⟩
  obtain ⟨o, ho⟩ : ∃ o, m.label 0 o = 3 := (m.label 0).surjective 3
  rcases eq_or_ne o 3 with rfl | h3
  · exact m.ideal_centre ⟨h2, ho⟩
  · have e := cuspAt_pillow m o h3
    rw [ho] at e
    have inv : ∀ x y, Relation.EqvGen idealCentre.VertexStep x y →
        (idealCentre.ideal x.1 x.2 ↔ idealCentre.ideal y.1 y.2) := fun x y h => by
      induction h with
      | rel a b hab =>
        obtain ⟨f, ha, hne, rfl⟩ := hab
        exact (by rw [ha]; exact (idealCentre.ideal_perm f _ hne).symm)
      | refl => rfl
      | symm a b _ ih => exact ih.symm
      | trans a b c _ _ ih ih' => exact ih.trans ih'
    exact (m.ideal_keep _ _).1 ((inv _ _ (Quot.eqvGen_exact e)).1 ⟨h2, rfl⟩)

/-- The old vertices keep their ideal status. -/
theorem isEmpty_bubbleMove_idealOld : IsEmpty (BubbleMove doubleSphere idealOld) := by
  refine ⟨fun m => ?_⟩
  have h : ∀ a, 2 ≤ (m.keep false).1 ∧ a = (3 : Fin 4) := fun a =>
    not_not.1 fun h => (m.ideal_keep false a).1 h
  exact absurd (h 0).2 (by decide)

/-! ### The move on pairings of faces -/

/-- The vertex maps of the pairing of faces are the gluing permutations. -/
theorem vertexMap_pairedGluing (T : GluedTetrahedra M) (t : T.Tet) (a : Fin 4) :
    (pairedGluing T).vertexMap (t, a) = T.gluingPerm t a := by
  show sideGluing T (t, a) = T.gluingPerm t a
  unfold GluedTetrahedra.gluingPerm sideGluing
  cases (T.side.symm (t, a)).2 <;> rfl

/-- On pairings of faces a bubble move is the move that puts two tetrahedra, glued along three
faces, into a face, up to isomorphism. -/
theorem exists_isMove02 (m : BubbleMove T T') :
    ∃ L : TetrahedralGluing (T.Tet ⊕ Fin 2),
      (pairedGluing T).IsMove02 L ∧ L.IsIso (pairedGluing T') := by
  classical
  let e : T.Tet ⊕ Fin 2 ≃ T'.Tet :=
    ((Equiv.refl _).sumCongr (Equiv.ofInjective _ m.pillow_injective)).trans
      ((m.keep.sumCongr (Equiv.refl _)).trans
        ((Equiv.sumComm _ _).trans (Equiv.sumCompl fun t => t ∈ Set.range m.pillow)))
  let π : T.Tet ⊕ Fin 2 → Perm (Fin 4) := Sum.elim (fun _ => 1) m.label
  let P := pairedGluing T'
  let up : (T.Tet ⊕ Fin 2) × Fin 4 → T'.Tet × Fin 4 := fun f => (e f.1, π f.1 f.2)
  let down : T'.Tet × Fin 4 → (T.Tet ⊕ Fin 2) × Fin 4 :=
    fun f => (e.symm f.1, (π (e.symm f.1)).symm f.2)
  have hud : ∀ f, up (down f) = f := fun f => by simp [up, down]
  have hdu : ∀ f, down (up f) = f := fun f => by simp [up, down]
  let L : TetrahedralGluing (T.Tet ⊕ Fin 2) :=
    { partner := fun f => down (P.partner (up f))
      vertexMap := fun f =>
        (π (down (P.partner (up f))).1)⁻¹ * P.vertexMap (up f) * π f.1
      partner_partner := fun f => by simp [hud, P.partner_partner, hdu]
      partner_ne := fun f h => P.partner_ne (up f) (by
        have := congrArg up h
        rwa [hud] at this)
      vertexMap_self := fun f => by
        simp only [Perm.mul_apply]
        show (π _).symm (P.vertexMap (up f) (up f).2) = _
        rw [P.vertexMap_self]
      vertexMap_partner := fun f => by
        simp only [hud, P.partner_partner, hdu, P.vertexMap_partner]
        group }
  have key : ∀ f g, P.partner (up f) = up g →
      L.partner f = g ∧ L.vertexMap f = (π g.1)⁻¹ * P.vertexMap (up f) * π f.1 := fun f g h => by
    have h' : down (P.partner (up f)) = g := (congrArg down h).trans (hdu g)
    exact ⟨h', by show (π (down (P.partner (up f))).1)⁻¹ * _ * _ = _; rw [h']⟩
  have inner := fun k hk => key (.inr 0, k) (.inr 1, k) (m.glue_inner k hk).1
  have first := key (.inl m.outerSide.1, m.outerSide.2) (.inr 0, 3) m.glue_first.1
  have second := key (.inl (T.neighbourSide m.outerSide.1 m.outerSide.2).1,
    (T.neighbourSide m.outerSide.1 m.outerSide.2).2) (.inr 1, 3) m.glue_second.1
  refine ⟨L, ⟨m.outerSide, 3, fun k hk => ⟨(inner k hk).1, ?_⟩, first.1, second.1, ?_,
    fun f h1 h2 => ?_⟩, e, π, fun f => ⟨(hud _).symm, ?_⟩⟩
  · refine (inner k hk).2.trans ?_
    show (m.label 1)⁻¹ * (pairedGluing T').vertexMap (m.pillow 0, m.label 0 k) * m.label 0 = 1
    rw [vertexMap_pairedGluing, (m.glue_inner k hk).2]
    group
  · refine second.2.trans ?_
    refine Eq.trans ?_ (congrArg (fun x => x * ((pairedGluing T).vertexMap
      (m.outerSide.1, m.outerSide.2))⁻¹) first.2.symm)
    show (m.label 1)⁻¹ * (pairedGluing T').vertexMap
        ((m.keep (T.neighbourSide m.outerSide.1 m.outerSide.2).1).1,
          (T.neighbourSide m.outerSide.1 m.outerSide.2).2) * 1 =
      (m.label 0)⁻¹ * (pairedGluing T').vertexMap ((m.keep m.outerSide.1).1, m.outerSide.2) * 1 *
        ((pairedGluing T).vertexMap (m.outerSide.1, m.outerSide.2))⁻¹
    simp only [vertexMap_pairedGluing]
    rw [m.glue_first.2, m.glue_second.2]
    group
  · obtain ⟨t, a⟩ := f
    obtain ⟨g1, g2⟩ := m.glue_keep t a h1 h2
    obtain ⟨k1, k2⟩ := key (.inl t, a)
      (.inl (T.neighbourSide t a).1, (T.neighbourSide t a).2) g1
    refine ⟨k1, k2.trans ?_⟩
    show (1 : Perm (Fin 4))⁻¹ * (pairedGluing T').vertexMap ((m.keep t).1, a) * 1 = _
    rw [vertexMap_pairedGluing, vertexMap_pairedGluing, g2]
    group
  · show P.vertexMap (up f) = π (down (P.partner (up f))).1 * L.vertexMap f * (π f.1)⁻¹
    simp only [L]
    group

end SpineCalculus.BubbleMoveSanity

end
