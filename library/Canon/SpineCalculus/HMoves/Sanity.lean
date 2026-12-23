/-
Tests of the moves on H-triangulations.
-/
import Canon.Lemmas.Knot.AmbientIsotopic
import Canon.Lemmas.SpineCalculus.HMoves.LuneSplit
import Canon.Lemmas.SpineCalculus.HMovesFacts
import Canon.Lemmas.SpineCalculus.MoveModels.Moves
import Canon.Lemmas.SpineCalculus.MoveModels.Twists
import Canon.Lemmas.SpineCalculus.Moves.Bubble.Linked
import Canon.Lemmas.SpineCalculus.Moves.DualGraph
import Canon.Lemmas.SpineCalculus.Moves.Renumber
import Canon.Manifold.Orientation.Sphere
import Canon.SpineCalculus.HMoves

/-!
# Tests: moves on H-triangulations

* Isotopy is an equivalence which carries the link along. A renaming of tetrahedra with an odd
  renumbering of vertices is an isotopy, as is a separate renumbering of each tetrahedron and the
  image at the end of an ambient isotopy.
  Triangulations with other numbers of tetrahedra, with a connected and a disconnected link, or
  with a pentagon and its mirror image are not isotopic.
* A 2–3 H-move adds one tetrahedron and keeps the link pointwise. A twist inside a kept
  tetrahedron or another pentagon spoils it.
* A lune H-move adds two tetrahedra, keeps exactly one copy of a split edge of the link, and its
  crushing maps the new link onto the old one and presses the new tetrahedra into the two faces.
* A bubble H-move adds two, its crushing presses them into the face and covers the old link
  outside the rerouted edge. Neither exchanges the two sheets of the double, as a crushing runs
  through homeomorphisms from the identity.
* Every face with an edge of the link, one or two, has a bubble H-move that reroutes that edge.
* Isotopy, each move and each inverse move is a step of the connection, which is an equivalence on
  the H-triangulations of links isotopic to `L` and on them alone.
* Sequences of isotopies, bubble moves and 2–3 moves alone are sequences of H-moves, and there is
  one of length two.
-/

noncomputable section

open Equiv TuraevViro TuraevViro.GluedTetrahedra SpineCalculus.MoveModels
open scoped unitInterval Manifold

namespace SpineCalculus.HMovesSanity

variable {M : Type*} [TopologicalSpace M] {L L' L'' : Set M}
  {H : HTriangulation M L} {H' : HTriangulation M L'} {H'' : HTriangulation M L''}

/-- The points of the link are the points of its edges. -/
theorem mem_link_iff (H : HTriangulation M L) (q : M) :
    q ∈ L ↔ ∃ (t : H.tri.Tet) (s : TetEdge) (x : stdSimplex ℝ (Fin 4)),
      H.tri.edge t s ∈ H.linkEdges ∧ (∀ a ∉ s.1, (x : Fin 4 → ℝ) a = 0) ∧
        H.tri.tetrahedronMap t (simplexPoint H.quasiRegular t x) = q := by
  conv_lhs => rw [← H.union_edges]
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨e, he, t, s, x, rfl, hx, rfl⟩
    exact ⟨t, s, ⟨x.1, x.2.1⟩, he, hx, rfl⟩
  · rintro ⟨t, s, x, he, hx, rfl⟩
    exact ⟨_, he, t, s, _, rfl, hx, rfl⟩

/-- One edge has the same points in each of its tetrahedra. -/
theorem exists_point_of_edge_eq {T : GluedTetrahedra M} (hT : T.IsQuasiRegular) {t u : T.Tet}
    {s s' : TetEdge} (h : T.edge t s = T.edge u s') {q : M}
    (hq : ∃ x : stdSimplex ℝ (Fin 4), (∀ a ∉ s.1, (x : Fin 4 → ℝ) a = 0) ∧
      T.tetrahedronMap t (simplexPoint hT t x) = q) :
    ∃ y : stdSimplex ℝ (Fin 4), (∀ a ∉ s'.1, (y : Fin 4 → ℝ) a = 0) ∧
      T.tetrahedronMap u (simplexPoint hT u y) = q := by
  let P : T.Tet × TetEdge → Prop := fun p => ∃ x : stdSimplex ℝ (Fin 4),
    (∀ a ∉ p.2.1, (x : Fin 4 → ℝ) a = 0) ∧ T.tetrahedronMap p.1 (simplexPoint hT p.1 x) = q
  suffices e : P (t, s) = P (u, s') from Eq.mp e hq
  refine QuotInvariant.apply_eq_of_mk_eq (r := T.EdgeStep) (f := P) ?_ h
  rintro ⟨t, s⟩ ⟨u, s'⟩ ⟨f, ht, ha, hu, hs⟩
  obtain rfl : t = _ := ht
  obtain rfl : u = _ := hu
  obtain ⟨s', hs'⟩ := s'
  obtain rfl : s' = _ := hs
  have glue : ∀ x y : stdSimplex ℝ (Fin 4), (x : Fin 4 → ℝ) (T.side (f, false)).2 = 0 →
      (y : Fin 4 → ℝ) = (x : Fin 4 → ℝ) ∘ (T.perm f).symm →
        T.tetrahedronMap _ (simplexPoint hT (T.side (f, true)).1 y) =
          T.tetrahedronMap _ (simplexPoint hT (T.side (f, false)).1 x) := fun x y hx hy =>
    (congrArg T.homeo (Quot.sound (r := GlueStep T.side T.perm T.ideal)
      ⟨f, rfl, hx, rfl, hy⟩)).symm
  refine propext ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨_, fun b => x.2.1 _, (Equiv.sum_comp (T.perm f).symm (x : Fin 4 → ℝ)).trans x.2.2⟩,
      fun b hb => hx _ fun h => hb ?_, glue x _ (hx _ ha) rfl⟩
    exact Finset.mem_image.2 ⟨_, h, Equiv.apply_symm_apply _ _⟩
  · rintro ⟨y, hy, rfl⟩
    have hy' : ∀ a ∉ s.1, (y : Fin 4 → ℝ) (T.perm f a) = 0 := fun a h => hy _ fun hc => h (by
      simpa using hc)
    exact ⟨⟨_, fun b => y.2.1 _, (Equiv.sum_comp (T.perm f) (y : Fin 4 → ℝ)).trans y.2.2⟩, hy',
      (glue _ y (hy' _ ha) (funext fun b =>
      show _ = (y : Fin 4 → ℝ) (T.perm f ((T.perm f).symm b)) by simp)).symm⟩

/-- The barycentre of a tetrahedron. -/
def middle : Tetra :=
  ⟨fun _ => 1 / 4, ⟨fun _ => by norm_num, by simp⟩, fun _ h => h.elim⟩

/-- A positive numbering alternates on the two tetrahedra of a double glued side to side. -/
theorem sign_double {T : GluedTetrahedra Sphere} (hT : T.IsQuasiRegular) {π : T.Tet → Perm (Fin 4)}
    (hπ : T.IsPositiveNumbering (Manifold.sphereOrientation 3) π) (f : T.Face)
    (hf : Perm.sign (T.perm f) = 1) :
    Perm.sign (π (T.side (f, true)).1) ≠ Perm.sign (π (T.side (f, false)).1) := by
  intro h
  have := sign_perm_eq_neg_one hT hπ f
  rw [map_mul, map_mul, hf, Perm.sign_symm, mul_one, h, Int.units_mul_self] at this
  exact absurd this (by decide)

/-! ### Isotopy -/

theorem isIsotopic_refl (H : HTriangulation M L) : IsIsotopic H H := IsIsotopic.refl H

theorem isIsotopic_symm (h : IsIsotopic H H') : IsIsotopic H' H := h.symm

theorem isIsotopic_trans (h : IsIsotopic H H') (h' : IsIsotopic H' H'') : IsIsotopic H H'' :=
  h.trans h'

theorem image_link_of_isIsotopic (h : IsIsotopic H H') : Knot.AmbientIsotopic L L' :=
  h.ambientIsotopic

theorem card_tet_of_isIsotopic {N : Type} [TopologicalSpace N] {K K' : Set N}
    {G : HTriangulation N K} {G' : HTriangulation N K'} (h : IsIsotopic G G') :
    Fintype.card G'.tri.Tet = Fintype.card G.tri.Tet := by
  obtain ⟨_, e, _⟩ := h
  exact (Fintype.card_congr e).symm

theorem isIsotopic_mapped (H : HTriangulation M L) (g : I → M ≃ₜ M)
    (hc : Continuous fun p : I × M => g p.1 p.2) (h0 : g 0 = Homeomorph.refl M) :
    IsIsotopic H (mapped H (g 1)) :=
  ⟨g, Equiv.refl _, fun _ => 1, hc, h0, fun t _ _ h =>
    congrArg (g 1) (congrArg (H.tri.tetrahedronMap t) (Subtype.ext (funext fun a => (h a).symm))),
    fun t s s' h => by
      rw [show s' = s from Subtype.ext (by simpa using h)]
      rfl⟩

theorem isIsotopic_bent : IsIsotopic doubleBH (mapped doubleBH (shearIsotopy 1)) :=
  isIsotopic_mapped doubleBH shearIsotopy continuous_shearIsotopy shearIsotopy_zero

theorem isIsotopic_renumbered : IsIsotopic doubleBH renumberedH := by
  refine ⟨fun _ => Homeomorph.refl Sphere, Function.Involutive.toPerm Bool.not Bool.not_not,
    fun _ => swap 0 1,
    by simpa using continuous_snd, rfl, fun t p p' hp => ?_, fun t s s' hs => ?_⟩
  · have h : push (renumbered.lab (!t)) (p' : Fin 4 → ℝ) = push (doubleB.lab t) p := by
      funext k
      simp only [push]
      refine (Equiv.sum_comp (swap (0 : Fin 4) 1) fun b =>
        if renumbered.lab (!t) b = k then (p' : Fin 4 → ℝ) b else 0).symm.trans
          (Finset.sum_congr rfl fun b _ => ?_)
      simp [hp]
    refine Subtype.ext ?_
    show (doubleB.point t p : Space) = (renumbered.point (!t) p' : Space)
    simp [SphereChart.point, direction, h]
  · have key : ∀ (t : Bool) (s : TetEdge),
        (∃ r ∈ renumberedSquare, renumbered.key (fun _ => false) r = renumbered.key (fun _ => false)
          (!t, ⟨s.1.image (swap 0 1),
            (Finset.card_image_of_injective _ (Equiv.injective _)).trans s.2⟩)) ↔
          ∃ r ∈ square, doubleB.key (fun _ => false) r = doubleB.key (fun _ => false) (t, s) := by
      decide +kernel
    obtain rfl : s' = ⟨s.1.image (swap 0 1),
        (Finset.card_image_of_injective _ (Equiv.injective _)).trans s.2⟩ := Subtype.ext hs
    exact ((SphereChart.edge_mem_chosen_iff isKey_renumbered _ (_, _)).trans (key t s)).trans
      (SphereChart.edge_mem_chosen_iff isKey_doubleB _ (t, s)).symm

theorem exists_isIsotopic_renumber (H : HTriangulation M L) (hL : L.Nonempty)
    (ρ : H.tri.Tet → Perm (Fin 4)) :
    ∃ (L'' : Set M) (H'' : HTriangulation M L'') (e : H.tri.Tet ≃ H''.tri.Tet),
      IsIsotopic H H'' ∧ ∀ (t : H.tri.Tet) (p : TuraevViro.truncatedTetrahedron (H.tri.ideal t))
        (p' : TuraevViro.truncatedTetrahedron (H''.tri.ideal (e t))),
          (∀ a, (p' : Fin 4 → ℝ) (ρ t a) = (p : Fin 4 → ℝ) a) →
            H''.tri.tetrahedronMap (e t) p' = H.tri.tetrahedronMap t p := by
  set X := LinkedTriangulation.ofHTriangulation H hL with hX
  have hXY : X.IsIsotopicTo (X.renumber ρ) := .of_carrying (X.carryingRenumber ρ)
  have h0 := LinkedTriangulation.level_ofHTriangulation H hL
  have hY := hXY.level_eq.trans h0
  obtain ⟨h, e, π, hc, hz, hmap, hlink⟩ := hXY.isIsotopic h0 hY
  refine ⟨_, (X.renumber ρ).toHTriangulation hY, Equiv.refl _, ⟨h, e, π, hc, hz, hmap, hlink⟩,
    fun t p p' hp => (tetrahedronMap_relabel H.quasiRegular ρ t p').trans ?_⟩
  refine congrArg (H.tri.tetrahedronMap t) (Subtype.ext (funext fun a => ?_))
  show (p' : Fin 4 → ℝ) ((ρ t)⁻¹.symm a) = (p : Fin 4 → ℝ) a
  rw [← hp a]
  rfl

theorem not_isIsotopic_bubbledH : ¬IsIsotopic doubleBH bubbledH := fun h =>
  absurd (card_tet_of_isIsotopic h) (by decide)

/-- A preconnected set has preconnected isotopic images. -/
theorem isPreconnected_of_ambientIsotopic {K K' : Set M} (h : Knot.AmbientIsotopic K K')
    (hK : IsPreconnected K) : IsPreconnected K' := by
  obtain ⟨f, rfl⟩ := h.exists_homeomorph
  exact hK.image f f.continuous.continuousOn

theorem not_isIsotopic_openedHopf : ¬IsIsotopic openedH openedHopf := fun h =>
  not_isPreconnected_bigons
    (isPreconnected_of_ambientIsotopic h.ambientIsotopic isPreconnected_openedSquare)

/-- The orientation of each of the five tetrahedra against the first. -/
def exchangedSign : Fin 5 → ℤˣ := ![1, 1, 1, -1, -1]

/-- A positive numbering of the five tetrahedra follows that table. -/
theorem sign_exchanged {π : exchanged.tri.Tet → Perm (Fin 4)}
    (hπ : exchanged.tri.IsPositiveNumbering (Manifold.sphereOrientation 3) π) :
    ∀ t : Fin 5, Perm.sign (π t) = exchangedSign t * Perm.sign (π (0 : Fin 5)) := by
  have h : ∀ f : Fin 10, Perm.sign (π (exchangedSide (f, true)).1) *
      Perm.sign (exchangedPerm f) * Perm.sign (π (exchangedSide (f, false)).1) = -1 := fun f => by
    have := sign_perm_eq_neg_one exchanged.isQuasiRegular hπ f
    rwa [map_mul, map_mul, Perm.sign_symm] at this
  have key : ∀ c : Fin 5 → ℤˣ,
      (∀ f : Fin 10, c (exchangedSide (f, true)).1 * Perm.sign (exchangedPerm f) *
        c (exchangedSide (f, false)).1 = -1) → ∀ t, c t = exchangedSign t * c 0 := by
    decide +kernel
  exact key (fun t => Perm.sign (π t)) h

theorem not_isIsotopic_mirror : ¬IsIsotopic exchangedH exchangedMirrorH := by
  rintro ⟨g, e, ρ, hc, h0, hmap, hlink⟩
  obtain ⟨π, hπ⟩ := exists_isPositiveNumbering (o := Manifold.sphereOrientation 3)
    exchanged.isQuasiRegular
  have hsign := sign_numbering_of_isIsotopic hc h0 (H := exchangedH) (H' := exchangedMirrorH)
    hmap hπ hπ (3 : Fin 5)
  rw [sign_exchanged hπ, sign_exchanged hπ (3 : Fin 5), ← mul_assoc] at hsign
  have key : ∀ (u : Fin 5) (r : Perm (Fin 4)),
      (∀ s : TetEdge, (∃ q ∈ mirrorPentagon, exchanged.key (fun _ => false) q =
          exchanged.key (fun _ => false)
            (u, ⟨s.1.image r, (Finset.card_image_of_injective _ r.injective).trans s.2⟩)) ↔
        ∃ q ∈ exchangedPentagon, exchanged.key (fun _ => false) q =
          exchanged.key (fun _ => false) (3, s)) →
        exchangedSign u ≠ Perm.sign r * exchangedSign 3 := by
    decide +kernel
  refine key (e (3 : Fin 5)) (ρ (3 : Fin 5)) (fun s => ?_) (mul_right_cancel hsign)
  exact ((SphereChart.edge_mem_chosen_iff isKey_exchanged _ (_, _)).symm.trans
    (hlink (3 : Fin 5) s _ rfl)).trans (SphereChart.edge_mem_chosen_iff isKey_exchanged _ (_, _))

/-! ### The 2–3 H-move -/

theorem card_tet_twoThreeHMove (m : TwoThreeHMove H H') :
    Nat.card H'.tri.Tet = Nat.card H.tri.Tet + 1 :=
  m.card_tet

theorem link_twoThreeHMove (m : TwoThreeHMove H H') : L' = L := m.link_eq

theorem nonempty_twoThreeHMove : Nonempty (TwoThreeHMove bubbledH exchangedH) :=
  ⟨exchangeMove⟩

theorem isEmpty_twoThreeHMove_lune : IsEmpty (TwoThreeHMove doubleLC openedC) :=
  ⟨fun m => by
    have h := m.card_tet
    simp [Nat.card_eq_fintype_card] at h⟩

theorem isEmpty_twoThreeHMove_mirror : IsEmpty (TwoThreeHMove bubbledH exchangedMirrorH) := by
  refine ⟨fun m => ?_⟩
  let z : Tetra := ⟨Pi.single 1 (1 / 2) + Pi.single 3 (1 / 2), ⟨fun k =>
    add_nonneg (by rw [Pi.single_apply]; split_ifs <;> norm_num)
      (by rw [Pi.single_apply]; split_ifs <;> norm_num),
    by simp [Finset.sum_add_distrib]; norm_num⟩, fun _ h => h.elim⟩
  have hz : exchanged.point 3 z ∈ exchanged.carrier mirrorPentagon :=
    (exchanged.mem_carrier_iff _ _).2 ⟨(3, side2 1 3), by simp [mirrorPentagon], z,
      fun a ha => by fin_cases a <;> simp [z, side2] at ha ⊢, rfl⟩
  rw [m.link_eq] at hz
  have hv : exchanged.vec 3 (push (exchanged.lab 3) z) = !₂[1 / 2, 0, 1 / 2, 0] := by
    ext i
    fin_cases i <;> simp [z, push, exchangedLab, low, Fin.sum_univ_four]
  have hk : 0 < ‖exchanged.vec 3 (push (exchanged.lab 3) z)‖⁻¹ :=
    inv_pos.2 (norm_pos_iff.2 (exchanged.vec_ne_zero 3 z.2.1))
  have hp : (exchanged.point 3 z : Space) =
      ‖exchanged.vec 3 (push (exchanged.lab 3) z)‖⁻¹ • !₂[1 / 2, 0, 1 / 2, 0] := by
    rw [← hv]
    rfl
  generalize ‖exchanged.vec 3 (push (exchanged.lab 3) z)‖⁻¹ = a at hk hp
  obtain ⟨c, d, hc, hd, h | h | h | h | h⟩ := (mem_bubbledPentagon_iff _).1 hz <;>
  · rw [hp] at h
    have h0 := congrArg (fun v : Space => v 0) h
    have h2 := congrArg (fun v : Space => v 2) h
    simp at h0 h2
    linarith

theorem isEmpty_twoThreeHMove_twisted : IsEmpty (TwoThreeHMove bubbledH twistedH) := by
  refine ⟨fun m => ?_⟩
  obtain ⟨t, ht⟩ : ∃ t, t ∉ Set.range m.oldTet := by
    by_contra! h
    have := Fintype.card_le_of_surjective _ (fun t => h t : Function.Surjective m.oldTet)
    simp at this
  have hsplit : ∀ u : Fin 5, twistVec 1 (exchanged.vec u (push (exchanged.lab u) middle)) 0 ≠ 0 ∨
      twistVec 1 (exchanged.vec u (push (exchanged.lab u) middle)) 1 ≠ 0 := by
    have hm : ∀ (u k : Fin 5), push (exchangedLab u) middle k =
        if k = ![1, 0, 2, 4, 3] u then 0 else 1 / 4 := by
      intro u k
      simp only [push, middle, Fin.sum_univ_four]
      fin_cases u <;> fin_cases k <;> simp +decide
    intro u
    fin_cases u <;> simp +decide [twistVec, twistHeight, hm, low]
  have hflat : ∀ t : Bool × Bool, bubbled.vec t (push (bubbled.lab t) middle) 0 = 0 ∧
      bubbled.vec t (push (bubbled.lab t) middle) 1 = 0 := by
    rintro ⟨a, c⟩
    cases a <;> simp +decide [middle, push, bubbledLab, fourLabels, Fin.sum_univ_four]
  have h := m.map_keep ⟨t, ht⟩ middle middle rfl
  generalize (m.keep ⟨t, ht⟩ : exchanged.tri.Tet) = u at h
  have hu : twistVec 1 (exchanged.point u middle : Space) =
      ‖twistVec 1 (exchanged.point u middle : Space)‖ • (bubbled.point t middle : Space) := by
    rw [show bubbled.point t middle = twistMap 1 (exchanged.point u middle) from h.symm]
    exact (smul_inv_smul₀ (norm_ne_zero_iff.2 (twistVec_ne_zero 1 _)) _).symm
  have hzero : ∀ i, bubbled.vec t (push (bubbled.lab t) middle) i = 0 →
      twistVec 1 (exchanged.vec u (push (exchanged.lab u) middle)) i = 0 := fun i hi => by
    have e : (exchanged.point u middle : Space) =
        ‖exchanged.vec u (push (exchanged.lab u) middle)‖⁻¹ •
          exchanged.vec u (push (exchanged.lab u) middle) := rfl
    have e' : (bubbled.point t middle : Space) =
        ‖bubbled.vec t (push (bubbled.lab t) middle)‖⁻¹ •
          bubbled.vec t (push (bubbled.lab t) middle) := rfl
    have := congrArg (fun v : Space => v i) hu
    dsimp only at this
    rw [e, e', twistVec_smul _ _ _ (inv_nonneg.2 (norm_nonneg _)), PiLp.smul_apply,
      PiLp.smul_apply, PiLp.smul_apply, hi, smul_zero, smul_zero, smul_eq_mul, mul_eq_zero] at this
    exact this.resolve_left (inv_ne_zero (norm_ne_zero_iff.2 (exchanged.vec_ne_zero u middle.2.1)))
  rcases hsplit u with h | h
  · exact h (hzero 0 (hflat t).1)
  · exact h (hzero 1 (hflat t).2)

/-! ### Crushing -/

theorem crushesTo_refl (T : GluedTetrahedra M) : CrushesTo T T id :=
  ⟨⟨Prod.snd, continuous_snd⟩, fun _ => rfl, fun _ _ => (Homeomorph.refl M).isHomeomorph,
    fun t _ _ h => congrArg (T.tetrahedronMap t) (Subtype.ext h)⟩

theorem not_crushesTo_exchangedSheets :
    (¬CrushesTo bubbled.tri doubleB.tri fun c => (false, !c)) ∧
      ¬CrushesTo opened.tri doubleL.tri fun c => (false, !c) := by
  have key : ∀ {T' T : GluedTetrahedra Sphere} (keep keep' : T.Tet → T'.Tet),
      CrushesTo T' T keep → CrushesTo T' T keep' → T.IsQuasiRegular → T'.IsQuasiRegular →
        ∀ f : T.Face, Perm.sign (T.perm f) = 1 →
          keep (T.side (f, false)).1 ≠ keep' (T.side (f, true)).1 := by
    intro T' T keep keep' h h' hT hT' f hf e
    obtain ⟨π, hπ⟩ := exists_isPositiveNumbering (o := Manifold.sphereOrientation 3) hT
    obtain ⟨π', hπ'⟩ := exists_isPositiveNumbering (o := Manifold.sphereOrientation 3) hT'
    refine sign_double hT hπ f hf ?_
    rw [← h'.sign_numbering_keep hT hT' hπ hπ', ← e, h.sign_numbering_keep hT hT' hπ hπ']
  exact ⟨fun h => key _ _ MoveModels.bubbleMove.crushes h doubleB.isQuasiRegular
      bubbled.isQuasiRegular (0 : Fin 4) rfl rfl,
    fun h => key _ _ luneMove.crushes h doubleL.isQuasiRegular opened.isQuasiRegular
      (0 : Fin 4) rfl rfl⟩

/-! ### The lune H-move -/

theorem card_tet_luneHMove {N : Type} [TopologicalSpace N] {K K' : Set N}
    {G : HTriangulation N K} {G' : HTriangulation N K'} (m : LuneHMove G G') :
    Fintype.card G'.tri.Tet = Fintype.card G.tri.Tet + 2 := by
  classical
  have h := Fintype.card_congr ((Equiv.ofInjective _ m.pillow_injective).sumCongr m.keep |>.trans
    (Equiv.sumCompl fun t => t ∈ Set.range m.pillow))
  simp only [Fintype.card_sum, Fintype.card_fin] at h
  omega

/-- An edge of the new link of a lune move is the edge of an old tetrahedron. -/
theorem exists_keep_edge (m : LuneHMove H H') (u : H'.tri.Tet) (s : TetEdge)
    (he : H'.tri.edge u s ∈ H'.linkEdges) :
    ∃ t s', H'.tri.edge (m.keep t).1 s' = H'.tri.edge u s := by
  by_cases hu : u ∈ Set.range m.pillow
  · obtain ⟨i, rfl⟩ := hu
    have across : ∀ (s : TetEdge) (v : H'.tri.Tet) (b : Fin 4), b ∉ s.1 → ∀ t a,
        H'.tri.neighbourSide (m.keep t).1 a = (v, b) →
          ∃ t' s', H'.tri.edge (m.keep t').1 s' = H'.tri.edge v s := fun s v b hb t a hn => by
      have h := H'.tri.neighbourSide_neighbourSide (m.keep t).1 a
      rw [hn] at h
      have e := edge_neighbourSide (T := H'.tri) v hb
      rw [show (H'.tri.neighbourSide v b).1 = (m.keep t).1 from congrArg Prod.fst h] at e
      exact ⟨t, _, e⟩
    by_cases h2 : m.label i 2 ∈ s.1 ∧ m.label i 3 ∈ s.1
    · have hs : s = ⟨{m.label i 2, m.label i 3},
          Finset.card_pair ((m.label i).injective.ne (by decide))⟩ := by
        refine Subtype.ext (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · simp [Finset.insert_subset_iff, h2]
        · rw [s.2, Finset.card_pair ((m.label i).injective.ne (by decide))]
      subst hs
      refine absurd he ?_
      fin_cases i
      · exact m.new_notMem
      · obtain ⟨hn, hg⟩ := m.glue_inner 0 (Or.inl rfl)
        have e := edge_neighbourSide (T := H'.tri) (m.pillow 0) (a := m.label 0 0)
          (s := ⟨{m.label 0 2, m.label 0 3},
            Finset.card_pair ((m.label 0).injective.ne (by decide))⟩) (by simp)
        rw [hn] at e
        refine fun h => m.new_notMem ?_
        rw [← e]
        refine Eq.mp (congrArg (· ∈ H'.linkEdges)
          (congrArg (H'.tri.edge (m.pillow 1)) (Subtype.ext ?_))) h
        change ({m.label 1 2, m.label 1 3} : Finset (Fin 4)) = _
        simp [hg, TetEdge.map, Finset.image_insert]
    · obtain ⟨i', hi'⟩ : ∃ i', m.label i (cavityApex i') ∉ s.1 := by
        rcases not_and_or.1 h2 with h | h
        · exact ⟨1, h⟩
        · exact ⟨0, h⟩
      fin_cases i
      · exact across s _ _ hi' _ _ (m.glue_first i').1
      · exact across s _ _ hi' _ _ (m.glue_second i').1
  · refine ⟨m.keep.symm ⟨u, hu⟩, s, ?_⟩
    rw [Equiv.apply_symm_apply]

theorem image_link_luneHMove (m : LuneHMove H H') :
    ∃ F : C(I × M, M), (∀ x, F (0, x) = x) ∧ (fun x => F (1, x)) '' L' = L := by
  obtain ⟨F, hF0, -, hF⟩ := m.crushes
  refine ⟨F, hF0, Set.ext fun q => ⟨?_, fun hq => ?_⟩⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨u, s, y, he, hy, rfl⟩ := (mem_link_iff H' q).1 hq
    obtain ⟨t, s', hs'⟩ := exists_keep_edge m u s he
    obtain ⟨x, hx, hxy⟩ := exists_point_of_edge_eq H'.quasiRegular hs'.symm ⟨y, hy, rfl⟩
    refine (mem_link_iff H _).2 ⟨t, s', x,
      (m.link_iff t s').2 ⟨t, s', rfl, by rwa [hs']⟩, hx, ?_⟩
    show _ = F (1, _)
    rw [← hxy]
    exact (hF t _ _ rfl).symm
  · obtain ⟨t, s, y, he, hy, rfl⟩ := (mem_link_iff H q).1 hq
    obtain ⟨t', s', hs', he'⟩ := (m.link_iff t s).1 he
    obtain ⟨x, hx, hxy⟩ := exists_point_of_edge_eq H.quasiRegular hs'.symm ⟨y, hy, rfl⟩
    exact ⟨_, (mem_link_iff H' _).2 ⟨_, s', x, he', hx, rfl⟩, (hF t' _ _ rfl).trans hxy⟩

theorem splitEdge_luneHMove (m : LuneHMove H H') :
    H.tri.edge (m.outerSide 0).1 (leadingEdge (m.outerMap 0)) ∈ H.linkEdges ↔
      ∃! p, H'.tri.edge (m.pillow p) (leadingEdge (m.label p)) ∈ H'.linkEdges :=
  m.splitEdge_mem_iff

theorem nonempty_luneHMove :
    Nonempty (LuneHMove doubleLH openedH) ∧ Nonempty (LuneHMove doubleLC openedC) :=
  ⟨⟨luneMove⟩, ⟨luneMoveCrossed⟩⟩

theorem isEmpty_luneHMove_exchange : IsEmpty (LuneHMove bubbledH exchangedH) :=
  ⟨fun m => absurd (card_tet_luneHMove m) (by decide)⟩

theorem crush_pillows_luneHMove [T2Space M] [CompactSpace M] [LocallyConnectedSpace M]
    (m : LuneHMove H H') :
    ∃ F : C(I × M, M), (∀ x, F (0, x) = x) ∧
      (∀ r : I, r < 1 → IsHomeomorph fun x => F (r, x)) ∧
      (∀ (t : H.tri.Tet) (p : TuraevViro.truncatedTetrahedron (H.tri.ideal t))
        (p' : TuraevViro.truncatedTetrahedron (H'.tri.ideal (m.keep t).1)),
          (p' : Fin 4 → ℝ) = p →
            F (1, H'.tri.tetrahedronMap (m.keep t).1 p') = H.tri.tetrahedronMap t p) ∧
      ∀ (i : Fin 2) (x : TuraevViro.truncatedTetrahedron (H'.tri.ideal (m.pillow i))),
        ∃ (j : Fin 2) (q : TuraevViro.truncatedTetrahedron (H.tri.ideal (m.outerSide j).1)),
          (q : Fin 4 → ℝ) (m.outerSide j).2 = 0 ∧
            H.tri.tetrahedronMap (m.outerSide j).1 q =
              F (1, H'.tri.tetrahedronMap (m.pillow i) x) := by
  obtain ⟨F, hF0, hF, hend⟩ := m.crushes
  exact ⟨F, hF0, hF, hend, fun i x => m.crush_pillow_mem_faces F hF hend i x⟩

theorem keep_luneHMove (m : LuneHMove doubleLH openedH) :
    ¬∀ c : Bool, (m.keep c).1 = (false, !c) := fun h => by
  have hm := m.crushes
  rw [show (fun c => (m.keep c).1) = fun c => ((false, !c) : Bool × Bool) from funext h] at hm
  exact not_crushesTo_exchangedSheets.2 hm

theorem isEmpty_luneHMove_crossed : IsEmpty (LuneHMove doubleLH openedC) := by
  refine ⟨fun m => ?_⟩
  have key : ∀ u : Bool × Bool, (∃ r ∈ openedCrossed,
      opened.key openedSheet r = opened.key openedSheet (u, side2 0 2)) ∧
      ¬∃ r ∈ square, doubleL.key (fun _ => false) r =
        doubleL.key (fun _ => false) (false, side2 0 2) := by decide +kernel
  have hm : doubleLH.tri.edge false (side2 0 2) ∈ doubleLH.linkEdges :=
    (m.link_iff false (side2 0 2)).2 ⟨false, side2 0 2, rfl,
      (SphereChart.edge_mem_chosen_iff isKey_opened _ (_, _)).2 (key (m.keep false).1).1⟩
  exact (key (m.keep false).1).2 ((SphereChart.edge_mem_chosen_iff isKey_doubleL _ (_, _)).1 hm)

/-! ### The bubble H-move -/

theorem card_tet_bubbleHMove {N : Type} [TopologicalSpace N] {K K' : Set N}
    {G : HTriangulation N K} {G' : HTriangulation N K'} (m : BubbleHMove G G') :
    Fintype.card G'.tri.Tet = Fintype.card G.tri.Tet + 2 := by
  classical
  have h := Fintype.card_congr ((Equiv.ofInjective _ m.pillow_injective).sumCongr m.keep |>.trans
    (Equiv.sumCompl fun t => t ∈ Set.range m.pillow))
  simp only [Fintype.card_sum, Fintype.card_fin] at h
  omega

theorem link_subset_bubbleHMove (m : BubbleHMove H H') :
    ∃ F : C(I × M, M), (∀ x, F (0, x) = x) ∧
      L \ H.tri.edgeSet (H.tri.edge m.outerSide.1 ⟨{m.outerMap 1, m.outerMap 2},
        Finset.card_pair (m.outerMap.injective.ne (by decide))⟩) ⊆ (fun x => F (1, x)) '' L' := by
  obtain ⟨F, hF0, -, hF⟩ := m.crushes
  refine ⟨F, hF0, fun q ⟨hq, hnot⟩ => ?_⟩
  obtain ⟨t, s, x, he, hx, rfl⟩ := (mem_link_iff H q).1 hq
  refine ⟨_, (mem_link_iff H' _).2 ⟨_, s, x, (m.link_iff t s).2 ⟨he, fun h => hnot ?_⟩, hx, rfl⟩,
    hF t _ _ rfl⟩
  rw [← h]
  exact ⟨t, s, _, rfl, hx, rfl⟩

theorem nonempty_bubbleHMove : Nonempty (BubbleHMove doubleBH bubbledH) :=
  ⟨MoveModels.bubbleMove⟩

theorem isEmpty_bubbleHMove_exchange : IsEmpty (BubbleHMove bubbledH exchangedH) :=
  ⟨fun m => absurd (card_tet_bubbleHMove m) (by decide)⟩

theorem crush_pillows_bubbleHMove [T2Space M] [CompactSpace M] [LocallyConnectedSpace M]
    (m : BubbleHMove H H') :
    ∃ F : C(I × M, M), (∀ x, F (0, x) = x) ∧
      (∀ r : I, r < 1 → IsHomeomorph fun x => F (r, x)) ∧
      (∀ (t : H.tri.Tet) (p : TuraevViro.truncatedTetrahedron (H.tri.ideal t))
        (p' : TuraevViro.truncatedTetrahedron (H'.tri.ideal (m.keep t).1)),
          (p' : Fin 4 → ℝ) = p →
            F (1, H'.tri.tetrahedronMap (m.keep t).1 p') = H.tri.tetrahedronMap t p) ∧
      ∀ (i : Fin 2) (x : TuraevViro.truncatedTetrahedron (H'.tri.ideal (m.pillow i))),
        ∃ q : TuraevViro.truncatedTetrahedron (H.tri.ideal m.outerSide.1),
          (q : Fin 4 → ℝ) m.outerSide.2 = 0 ∧
            H.tri.tetrahedronMap m.outerSide.1 q =
              F (1, H'.tri.tetrahedronMap (m.pillow i) x) := by
  obtain ⟨F, hF0, hF, hend⟩ := m.crushes
  exact ⟨F, hF0, hF, hend, fun i x => m.crush_pillow_mem_face F hF hend i x⟩

theorem keep_bubbleHMove (m : BubbleHMove doubleBH bubbledH) :
    ¬∀ c : Bool, (m.keep c).1 = (false, !c) := fun h => by
  have hm := m.crushes
  rw [show (fun c => (m.keep c).1) = fun c => ((false, !c) : Bool × Bool) from funext h] at hm
  exact not_crushesTo_exchangedSheets.1 hm

theorem keep_bubbleHMove_crossed (m : BubbleHMove doubleBH bubbledCrossedH) :
    (m.keep false).1 ≠ (false, false) := fun h => by
  have key : (∃ r ∈ bubbledCrossing, bubbled.key (fun _ => false) r =
      bubbled.key (fun _ => false) ((false, false), side2 0 2)) ∧
      ¬∃ r ∈ square, doubleB.key (fun _ => false) r =
        doubleB.key (fun _ => false) (false, side2 0 2) := by decide +kernel
  have hm := (m.link_iff false (side2 0 2)).1 (by
    rw [h]
    exact (SphereChart.edge_mem_chosen_iff isKey_bubbled _ (_, _)).2 key.1)
  exact key.2 ((SphereChart.edge_mem_chosen_iff isKey_doubleB _ (_, _)).1 hm.1)

/-- On every face with an edge of the link, from either side, a bubble H-move reroutes that edge. -/
theorem exists_bubbleHMove [T2Space M] (H : HTriangulation M L) (f : H.tri.Face) (π : Perm (Fin 4))
    (hπ : π 3 = (H.tri.side (f, false)).2)
    (h : H.tri.edge (H.tri.side (f, false)).1
      ⟨{π 1, π 2}, Finset.card_pair (π.injective.ne (by decide))⟩ ∈ H.linkEdges) :
    ∃ (L' : Set M) (H' : HTriangulation M L') (m : BubbleHMove H H'),
      m.outerSide = H.tri.side (f, false) ∧ m.outerMap = π := by
  have hL : L.Nonempty := by
    rw [← H.union_edges]
    exact ⟨_, Set.mem_biUnion h ⟨_, _, simplexPoint H.quasiRegular (H.tri.side (f, false)).1
      ⟨_, single_mem_stdSimplex ℝ (π 1)⟩, rfl,
        fun a ha => Pi.single_eq_of_ne (fun e => ha (by simp [e])) _, rfl⟩⟩
  obtain ⟨tri, qr, edges, two, hu⟩ := H
  subst hu
  let X := LinkedTriangulation.ofHTriangulation ⟨tri, qr, edges, two, rfl⟩ hL
  let s : X.BubbleSite :=
    ⟨f, π, hπ, by rw [edgeOf_eq (π.injective.ne (by decide : (1 : Fin 4) ≠ 2))]; exact h⟩
  exact ⟨_, _, s.hMove (LinkedTriangulation.level_ofHTriangulation _ hL), rfl, rfl⟩

/-! ### Connection by H-moves -/

theorem isHMoveConnected_refl (h : Knot.AmbientIsotopic L L') (H' : HTriangulation M L') :
    IsHMoveConnected L H' H' :=
  ⟨⟨h, h⟩, Relation.ReflTransGen.refl⟩

/-- A sequence of steps read backwards, for a link isotopic to the first. -/
theorem reflTransGen_isHStep_symm {K : Set M} (hK : Knot.AmbientIsotopic K L)
    {X Y : Σ K : Set M, HTriangulation M K} (h : Relation.ReflTransGen (IsHStep L) X Y) :
    Relation.ReflTransGen (IsHStep K) X Y ∧ Relation.ReflTransGen (IsHStep K) Y X := by
  have hmap : ∀ {A B}, IsHStep L A B → IsHStep K A B := fun hs =>
    ⟨⟨hK.trans hs.1.1, hK.trans hs.1.2⟩, hs.2⟩
  induction h with
  | refl => exact ⟨.refl, .refl⟩
  | tail _ hs ih => exact ⟨ih.1.tail (hmap hs), .head ((hmap hs).symm) ih.2⟩

theorem isHMoveConnected_symm (h : IsHMoveConnected L H' H'') : IsHMoveConnected L H'' H' := by
  exact ⟨⟨h.1.2, h.1.1⟩, (reflTransGen_isHStep_symm (.refl _) h.2).2⟩

theorem isHMoveConnected_trans {K : Set M} {G : HTriangulation M K}
    (h : IsHMoveConnected L H' H'') (h' : IsHMoveConnected L H'' G) : IsHMoveConnected L H' G :=
  ⟨⟨h.1.1, h'.1.2⟩, h.2.trans h'.2⟩

theorem ambientIsotopic_of_isHMoveConnected (h : IsHMoveConnected L H' H'') :
    Knot.AmbientIsotopic L' L'' ∧ Knot.AmbientIsotopic L L'' :=
  ⟨h.1.1.symm.trans h.1.2, h.1.2⟩

theorem isHMoveConnected_of_ambientIsotopic {K : Set M} (hK : Knot.AmbientIsotopic K L)
    (h : IsHMoveConnected L H' H'') : IsHMoveConnected K H' H'' :=
  ⟨⟨hK.trans h.1.1, hK.trans h.1.2⟩, (reflTransGen_isHStep_symm hK h.2).1⟩

theorem isHMoveConnected_isotopy (hi : IsIsotopic doubleBH renumberedH) :
    IsHMoveConnected (doubleB.carrier square) doubleBH renumberedH :=
  have h := image_link_of_isIsotopic hi
  ⟨⟨.refl _, h⟩, Relation.ReflTransGen.single ⟨⟨.refl _, h⟩, Or.inl hi⟩⟩

theorem ambientIsotopic_exchangedPentagon :
    Knot.AmbientIsotopic (doubleB.carrier square) (exchanged.carrier exchangedPentagon) := by
  rw [carrier_exchangedPentagon]
  exact ambientIsotopic_bubbledPentagon

theorem ambientIsotopic_openedCrossed :
    Knot.AmbientIsotopic (doubleL.carrier crossedSquare) (opened.carrier openedCrossed) := by
  rw [carrier_openedCrossed]
  exact .refl _

theorem isHStep_isotopy :
    IsHStep (doubleB.carrier square) ⟨_, doubleBH⟩ ⟨_, renumberedH⟩ ∧
      IsHStep (doubleB.carrier square) ⟨_, renumberedH⟩ ⟨_, doubleBH⟩ :=
  have hi := isIsotopic_renumbered
  have h := image_link_of_isIsotopic hi
  ⟨⟨⟨.refl _, h⟩, Or.inl hi⟩, ⟨⟨h, .refl _⟩, Or.inl hi.symm⟩⟩

theorem isHStep_bubble : IsHStep (doubleB.carrier square) ⟨_, doubleBH⟩ ⟨_, bubbledH⟩ :=
  ⟨⟨.refl _, ambientIsotopic_bubbledPentagon⟩,
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨MoveModels.bubbleMove⟩)))))⟩

theorem isHStep_bubble_back : IsHStep (doubleB.carrier square) ⟨_, bubbledH⟩ ⟨_, doubleBH⟩ :=
  ⟨⟨ambientIsotopic_bubbledPentagon, .refl _⟩,
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨MoveModels.bubbleMove⟩)))))⟩

theorem isHStep_exchange : IsHStep (doubleB.carrier square) ⟨_, bubbledH⟩ ⟨_, exchangedH⟩ :=
  ⟨⟨ambientIsotopic_bubbledPentagon, ambientIsotopic_exchangedPentagon⟩,
    Or.inr (Or.inl ⟨exchangeMove⟩)⟩

theorem isHStep_exchange_back : IsHStep (doubleB.carrier square) ⟨_, exchangedH⟩ ⟨_, bubbledH⟩ :=
  ⟨⟨ambientIsotopic_exchangedPentagon, ambientIsotopic_bubbledPentagon⟩,
    Or.inr (Or.inr (Or.inl ⟨exchangeMove⟩))⟩

theorem isHStep_lune : IsHStep (doubleL.carrier crossedSquare) ⟨_, doubleLC⟩ ⟨_, openedC⟩ :=
  ⟨⟨.refl _, ambientIsotopic_openedCrossed⟩,
    Or.inr (Or.inr (Or.inr (Or.inl ⟨luneMoveCrossed⟩)))⟩

theorem isHStep_lune_back : IsHStep (doubleL.carrier crossedSquare) ⟨_, openedC⟩ ⟨_, doubleLC⟩ :=
  ⟨⟨ambientIsotopic_openedCrossed, .refl _⟩,
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨luneMoveCrossed⟩))))⟩

theorem isHMoveConnected_doubleBH_exchangedH :
    IsHMoveConnected (doubleB.carrier square) doubleBH exchangedH :=
  ⟨⟨.refl _, ambientIsotopic_exchangedPentagon⟩,
    (Relation.ReflTransGen.single isHStep_bubble).tail isHStep_exchange⟩

theorem not_isHMoveConnected_openedHopf :
    ¬IsHMoveConnected (opened.carrier openedSquare) openedH openedHopf := fun h =>
  not_isPreconnected_bigons
    (isPreconnected_of_ambientIsotopic h.1.2 isPreconnected_openedSquare)

theorem isHMoveConnected_refl_iff (K : Set M) :
    IsHMoveConnected K H H ↔ Knot.AmbientIsotopic K L :=
  ⟨fun h => h.1.1, fun h => ⟨⟨h, h⟩, .refl⟩⟩

theorem not_isHMoveConnected_empty :
    ¬IsHMoveConnected (∅ : Set Sphere) openedH openedH := fun h => by
  obtain ⟨f, hf⟩ := h.1.1.exists_homeomorph
  rw [Set.image_empty] at hf
  let z : Tetra := ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0, fun _ h => h.elim⟩
  have hp : opened.point (false, false) z ∈ opened.carrier openedSquare :=
    (opened.mem_carrier_iff openedSquare _).2 ⟨_, Finset.mem_insert_self _ _, z,
      fun a ha => Pi.single_eq_of_ne (fun e => ha (by simp [side2, e])) _, rfl⟩
  rw [← hf] at hp
  exact hp

theorem isHMoveConnected_exchangedH_doubleBH :
    IsHMoveConnected (doubleB.carrier square) exchangedH doubleBH :=
  isHMoveConnected_symm isHMoveConnected_doubleBH_exchangedH

theorem isHMoveConnected_lune :
    IsHMoveConnected (doubleL.carrier crossedSquare) doubleLC openedC ∧
      IsHMoveConnected (doubleL.carrier crossedSquare) openedC doubleLC :=
  have h : IsHMoveConnected (doubleL.carrier crossedSquare) doubleLC openedC :=
    ⟨⟨.refl _, ambientIsotopic_openedCrossed⟩, Relation.ReflTransGen.single isHStep_lune⟩
  ⟨h, isHMoveConnected_symm h⟩

/-- A step without lune moves: an isotopy, a bubble move or a 2–3 move, either way round. -/
def IsSourceStep (L : Set M) (X Y : Σ K : Set M, HTriangulation M K) : Prop :=
  (Knot.AmbientIsotopic L X.1 ∧ Knot.AmbientIsotopic L Y.1) ∧
    (IsIsotopic X.2 Y.2 ∨ Nonempty (BubbleHMove X.2 Y.2) ∨ Nonempty (BubbleHMove Y.2 X.2) ∨
      Nonempty (TwoThreeHMove X.2 Y.2) ∨ Nonempty (TwoThreeHMove Y.2 X.2))

/-- A connection by bubble moves, 2–3 moves and isotopies alone is a connection by H-moves. -/
theorem isHMoveConnected_of_sourceSteps {K L₁ L₂ : Set M} {H₁ : HTriangulation M L₁}
    {H₂ : HTriangulation M L₂} (h₁ : Knot.AmbientIsotopic K L₁) (h₂ : Knot.AmbientIsotopic K L₂)
    (h : Relation.ReflTransGen (IsSourceStep K) ⟨L₁, H₁⟩ ⟨L₂, H₂⟩) :
    IsHMoveConnected K H₁ H₂ := by
  refine ⟨⟨h₁, h₂⟩, Relation.ReflTransGen.mono (fun X Y hs => ⟨hs.1, ?_⟩) _ _ h⟩
  rcases hs.2 with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))

/-- The double and the five tetrahedra around an edge differ by such a sequence, back and forth. -/
theorem sourceSteps_doubleBH_exchangedH :
    Relation.ReflTransGen (IsSourceStep (doubleB.carrier square)) ⟨_, doubleBH⟩ ⟨_, exchangedH⟩ ∧
      Relation.ReflTransGen (IsSourceStep (doubleB.carrier square)) ⟨_, exchangedH⟩
        ⟨_, doubleBH⟩ :=
  have b := ambientIsotopic_bubbledPentagon
  have e := ambientIsotopic_exchangedPentagon
  ⟨(Relation.ReflTransGen.single (b := ⟨_, bubbledH⟩)
        ⟨⟨.refl _, b⟩, Or.inr (Or.inl ⟨MoveModels.bubbleMove⟩)⟩).tail
      ⟨⟨b, e⟩, Or.inr (Or.inr (Or.inr (Or.inl ⟨exchangeMove⟩)))⟩,
    (Relation.ReflTransGen.single (b := ⟨_, bubbledH⟩)
        ⟨⟨e, b⟩, Or.inr (Or.inr (Or.inr (Or.inr ⟨exchangeMove⟩)))⟩).tail
      ⟨⟨b, .refl _⟩, Or.inr (Or.inr (Or.inl ⟨MoveModels.bubbleMove⟩))⟩⟩

end SpineCalculus.HMovesSanity

end
