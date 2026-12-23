/-
Tests for decorated ideal triangulations.
-/
import Canon.Surface.IdealTriangulation.Decorated
import Canon.Lemmas.Surface.IdealRealization.Connected
import Canon.Lemmas.Surface.IdealRealization.EulerCharacteristic
import Canon.Lemmas.Surface.IdealRealization.Hausdorff
import Canon.Lemmas.Surface.IdealTriangulation

/-!
# Tests for `DecoratedIdealTriangulation`

* A decorated ideal triangulation is an ideal triangulation and a corner for every face, and
  nothing else: it is determined by the two, every ideal triangulation with every choice of
  corners is one, each face has three possible corners, and an ideal triangulation with
  finitely many faces has `3 ^ (number of faces)` decorations.
* Without an ideal triangulation there is no decorated one: a nonempty space has none without
  faces.
* The regime of the source: when no edge is a boundary edge, as on a punctured surface, there
  are `-2 χ(S)` triangles and `-3 χ(S)` edges, and `χ(S) < 0`; for the surface of genus `g` with
  `s` punctures `χ(S) = 2 - 2 g - s`, so this is the condition `2 g - 2 + s > 0`.
* Example of the source's kind: the once-punctured torus glued from two triangles, with the
  distinguished corners `0` and `2`; its triangulation has nine decorations; the space is
  connected and Hausdorff with Euler characteristic `-1`.
-/

namespace DecoratedIdealTriangulationSanity

open Surface Surface.IdealTriangulation

section General

variable {S : Type*} [TopologicalSpace S] {F E : Type*}

/-- A decorated ideal triangulation is determined by its ideal triangulation and its
distinguished corners. -/
theorem eq_iff (τ τ' : DecoratedIdealTriangulation S F E) :
    τ = τ' ↔ τ.toIdealTriangulation = τ'.toIdealTriangulation ∧ τ.corner = τ'.corner := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    cases τ
    cases τ'
    simp only at h1 h2
    subst h1 h2
    rfl

/-- Every ideal triangulation with every choice of a corner in each face is the underlying
triangulation and the decoration of exactly one decorated ideal triangulation. -/
theorem existsUnique_of_corner (T : IdealTriangulation S F E) (c : F → Fin 3) :
    ∃! τ : DecoratedIdealTriangulation S F E, τ.toIdealTriangulation = T ∧ τ.corner = c :=
  ⟨⟨T, c⟩, ⟨rfl, rfl⟩, fun _ h => (eq_iff _ _).2 h⟩

/-- The distinguished corner of a face is one of its three corners. -/
theorem corner_eq (τ : DecoratedIdealTriangulation S F E) (f : F) :
    τ.corner f = 0 ∨ τ.corner f = 1 ∨ τ.corner f = 2 := by
  generalize τ.corner f = k
  revert k
  decide

/-- An ideal triangulation with finitely many faces has `3 ^ (number of faces)` decorations:
the corners of different faces are chosen independently. -/
theorem card_decorations [Finite F] (T : IdealTriangulation S F E) :
    Nat.card {τ : DecoratedIdealTriangulation S F E // τ.toIdealTriangulation = T} =
      3 ^ Nat.card F := by
  have e : {τ : DecoratedIdealTriangulation S F E // τ.toIdealTriangulation = T} ≃
      (F → Fin 3) :=
    { toFun := fun τ => τ.1.corner
      invFun := fun c => ⟨⟨T, c⟩, rfl⟩
      left_inv := fun τ => Subtype.ext ((eq_iff _ _).2 ⟨τ.2.symm, rfl⟩)
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_fin]

/-- A nonempty space has no ideal triangulation without faces, hence no decorated one. -/
theorem isEmpty_of_isEmpty_faces [IsEmpty F] [Nonempty S] :
    IsEmpty (DecoratedIdealTriangulation S F E) := by
  refine ⟨fun τ => ?_⟩
  obtain ⟨s⟩ := ‹Nonempty S›
  induction τ.toHomeomorph.symm s using Quot.ind with
  | _ p => exact isEmptyElim p.1

/-- The regime of the source.  On a space `S` whose decorated ideal triangulation `τ` has no
boundary edge, as on a punctured surface, the triangulation has `-2 χ(S)` triangles and
`-3 χ(S)` edges.  For the surface of genus `g` with `s` punctures, where `χ(S) = 2 - 2 g - s`,
these are `2 (2 g - 2 + s)` triangles and `3 (2 g - 2 + s)` edges. -/
theorem card_faces_and_card_edges {S : Type*} [TopologicalSpace S] {F E : Type*}
    (τ : DecoratedIdealTriangulation S F E)
    (h : ∀ e, ¬ τ.toIdealTriangulation.IsBoundaryEdge e) :
    (Nat.card F : ℤ) = -2 * AlgebraicTopology.eulerCharacteristic S ∧
      (Nat.card E : ℤ) = -3 * AlgebraicTopology.eulerCharacteristic S := by
  have : IsEmpty {e : E // τ.toIdealTriangulation.IsBoundaryEdge e} := ⟨fun e => h e.1 e.2⟩
  have h0 : Nat.card {e : E // τ.toIdealTriangulation.IsBoundaryEdge e} = 0 :=
    Nat.card_of_isEmpty
  have h1 := τ.toIdealTriangulation.card_faces_eq
  have h2 := τ.toIdealTriangulation.card_edges_eq
  rw [h0] at h1 h2
  exact ⟨by simpa using h1, by simpa using h2⟩

/-- The condition `2 g - 2 + s > 0` of the source is forced: a nonempty space with a decorated
ideal triangulation without boundary edges has negative Euler characteristic, and for the
surface of genus `g` with `s` punctures `χ(S) = -(2 g - 2 + s)`. -/
theorem eulerCharacteristic_neg {S : Type*} [TopologicalSpace S] [Nonempty S] {F E : Type*}
    (τ : DecoratedIdealTriangulation S F E)
    (h : ∀ e, ¬ τ.toIdealTriangulation.IsBoundaryEdge e) :
    AlgebraicTopology.eulerCharacteristic S < 0 := by
  have h1 := (card_faces_and_card_edges τ h).1
  have : Finite F := τ.toIdealTriangulation.finite_faces
  have hF : 0 < Nat.card F := by
    rw [Nat.card_pos_iff]
    refine ⟨?_, inferInstance⟩
    obtain ⟨s⟩ := ‹Nonempty S›
    induction τ.toHomeomorph.symm s using Quot.ind with
    | _ p => exact ⟨p.1⟩
  omega

end General

/-- A surface of the source's kind: the once-punctured torus, glued from two triangles whose
sides carry the same labels.  It has a decorated ideal triangulation without boundary edges
whose distinguished corners are the corner `0` of the first triangle and the corner `2` of the
second, and its triangulation has nine decorations. -/
theorem exists_puncturedTorus :
    ∃ τ : DecoratedIdealTriangulation (IdealRealization fun (_ : Fin 2) (k : Fin 3) => k)
        (Fin 2) (Fin 3),
      (∀ e, ¬ τ.toIdealTriangulation.IsBoundaryEdge e) ∧ τ.corner 0 = 0 ∧ τ.corner 1 = 2 ∧
        Nat.card {τ' : DecoratedIdealTriangulation
          (IdealRealization fun (_ : Fin 2) (k : Fin 3) => k) (Fin 2) (Fin 3) //
            τ'.toIdealTriangulation = τ.toIdealTriangulation} = 9 := by
  refine ⟨⟨ofSide (fun _ k => k) (fun e => ⟨0, e, rfl⟩) (by unfold SideLeTwo; decide), ![0, 2]⟩,
    ?_, rfl, rfl, ?_⟩
  · rintro e ⟨p, -, hp⟩
    have h0 : ((0 : Fin 2), e) = p := hp (0, e) rfl
    have h1 : ((1 : Fin 2), e) = p := hp (1, e) rfl
    have h2 : (0 : Fin 2) = 1 := congrArg Prod.fst (h0.trans h1.symm)
    exact absurd h2 (by decide)
  · rw [card_decorations, Nat.card_fin]
    norm_num

/-- The space of `exists_puncturedTorus` has the invariants of the torus with one puncture, the
surface of the source's kind with `g = 1` and `s = 1`: it is connected and Hausdorff, and its
Euler characteristic is `2 - 2 g - s = -1`, so that by `card_faces_and_card_edges` each of its
decorated ideal triangulations has `2` triangles and `3` edges. -/
theorem puncturedTorus_invariants :
    ConnectedSpace (IdealRealization fun (_ : Fin 2) (k : Fin 3) => k) ∧
      T2Space (IdealRealization fun (_ : Fin 2) (k : Fin 3) => k) ∧
      AlgebraicTopology.eulerCharacteristic
        (IdealRealization fun (_ : Fin 2) (k : Fin 3) => k) = -1 := by
  have T : IdealTriangulation (IdealRealization fun (_ : Fin 2) (k : Fin 3) => k) (Fin 2)
      (Fin 3) := ofSide (fun _ k => k) (fun e => ⟨0, e, rfl⟩) (by unfold SideLeTwo; decide)
  refine ⟨?_, T.t2Space, ?_⟩
  · have hc : ∀ f : Fin 2, IsConnected (Set.range
        (IdealRealization.mk (fun (_ : Fin 2) (k : Fin 3) => k) f)) := fun f =>
      isConnected_range (IdealRealization.continuous_mk _ f)
    have hx : sideAt 0 (1 / 2) ∈ idealTriangle := sideAt_mem 0 (by norm_num) (by norm_num)
    have hg : IdealRealization.mk (fun (_ : Fin 2) (k : Fin 3) => k) 0 ⟨_, hx⟩ =
        IdealRealization.mk (fun (_ : Fin 2) (k : Fin 3) => k) 1 ⟨_, hx⟩ :=
      IdealRealization.mk_eq_mk_of_glued ⟨0, 0,
        (show ((0 : Fin 2), (0 : Fin 3)) ≠ (1, 0) by decide), rfl, sideAt_add_two 0 (1 / 2),
        sideAt_add_two 0 (1 / 2), by
          change sideAt 0 (1 / 2) 0 = sideAt 0 (1 / 2) (0 + 1)
          rw [sideAt_self, sideAt_add_one]
          norm_num, by
          change sideAt 0 (1 / 2) (0 + 1) = sideAt 0 (1 / 2) 0
          rw [sideAt_self, sideAt_add_one]
          norm_num⟩
    have hu : Set.range (IdealRealization.mk (fun (_ : Fin 2) (k : Fin 3) => k) 0) ∪
        Set.range (IdealRealization.mk (fun (_ : Fin 2) (k : Fin 3) => k) 1) = Set.univ := by
      refine Set.eq_univ_of_forall fun z => ?_
      obtain ⟨f, x, rfl⟩ := IdealRealization.exists_rep z
      fin_cases f
      · exact Or.inl ⟨x, rfl⟩
      · exact Or.inr ⟨x, rfl⟩
    have hi : (Set.range (IdealRealization.mk (fun (_ : Fin 2) (k : Fin 3) => k) 0) ∩
        Set.range (IdealRealization.mk (fun (_ : Fin 2) (k : Fin 3) => k) 1)).Nonempty :=
      ⟨_, Set.mem_range_self (⟨_, hx⟩ : idealTriangle), (⟨_, hx⟩ : idealTriangle), hg.symm⟩
    have h := IsConnected.union hi (hc 0) (hc 1)
    rw [hu] at h
    exact connectedSpace_iff_univ.2 h
  · rw [T.eulerCharacteristic_eq, Nat.card_fin, Nat.card_fin]
    norm_num

end DecoratedIdealTriangulationSanity
