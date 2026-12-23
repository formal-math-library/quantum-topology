import Canon.Other.Proofs.Lemmas.Skein.Triangulation.Flip
import Canon.Other.Proofs.Skein.ChekhovFock.Seed
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# Orientation reversal and vertices of a triangle gluing

Reversing the orientation of every face exchanges the steps round a vertex with their inverses and
negates the skew adjacency matrix. A gluing has a height exactly when no corner comes back to
itself on turning about its vertex, and then the last dart of each fan labels the vertices.

## Main definitions

* `Canon.TriangleGluing.mirror`: the gluing with the opposite orientation.
-/

namespace Canon.TriangleGluing

variable {E F : Type*} {M : Set E}

/-- The same side of a face when its orientation is reversed. -/
def reverseSide : Equiv.Perm (F × Fin 3) :=
  Equiv.prodCongr (Equiv.refl F) (Equiv.neg (Fin 3))

/-- Reversing twice does nothing. -/
@[simp] theorem reverseSide_reverseSide (d : F × Fin 3) : reverseSide (reverseSide d) = d := by
  obtain ⟨f, n⟩ := d
  simp [reverseSide]

/-- The face of a reversed side. -/
@[simp] theorem reverseSide_fst (d : F × Fin 3) : (reverseSide d).1 = d.1 := rfl

/-- Reversal turns the next side into the one before. -/
theorem reverseSide_nextSide (d : F × Fin 3) :
    reverseSide (nextSide d) = nextSide (nextSide (reverseSide d)) := by
  obtain ⟨f, n⟩ := d
  have : ∀ n : Fin 3, -(n + 1) = -n + 1 + 1 := by decide
  exact Prod.ext rfl (this n)

/-- The gluing with the orientation of every face reversed. -/
def mirror (G : TriangleGluing E F) : TriangleGluing E F where
  side f n := G.side (reverseSide (f, n)).1 (reverseSide (f, n)).2
  ncard_incidences e := by
    have h : {p : F × Fin 3 | G.side (reverseSide (p.1, p.2)).1 (reverseSide (p.1, p.2)).2 = e} =
        reverseSide ⁻¹' {p | G.side p.1 p.2 = e} := rfl
    rw [h, Set.ncard_preimage_of_injective_subset_range (Equiv.injective _) (by simp)]
    exact G.ncard_incidences e

variable {G G' : TriangleGluing E F}

/-- The sides of the reversed gluing. -/
@[simp] theorem mirror_side (d : F × Fin 3) :
    G.mirror.side d.1 d.2 = G.side (reverseSide d).1 (reverseSide d).2 := rfl

/-- Reversing the orientation twice gives the gluing back. -/
@[simp] theorem mirror_mirror (G : TriangleGluing E F) : G.mirror.mirror = G := by
  obtain ⟨side, h⟩ := G
  simp [mirror, reverseSide]

/-- Reversal keeps interior edges. -/
theorem subset_interior_mirror (hM : M ⊆ {e | G.IsInteriorEdge e}) :
    M ⊆ {e | G.mirror.IsInteriorEdge e} := fun e he => by
  change (reverseSide ⁻¹' {p | G.side p.1 p.2 = e}).ncard = 2
  rw [Set.ncard_preimage_of_injective_subset_range (Equiv.injective _) (by simp)]
  exact hM he

/-- Sides glued after reversal. -/
theorem glued_mirror_iff {a b : F × Fin 3} :
    G.mirror.Glued M a b ↔ G.Glued M (reverseSide a) (reverseSide b) := by
  simp [Glued]

/-- Reversal keeps the parts of the cut surface. -/
theorem linked_mirror_iff {f g : F} : G.mirror.Linked M f g ↔ G.Linked M f g := by
  have key : (fun f g => ∃ a b, G.mirror.Glued M a b ∧ a.1 = f ∧ b.1 = g) =
      fun f g => ∃ a b, G.Glued M a b ∧ a.1 = f ∧ b.1 = g := by
    funext f g
    refine propext ⟨fun ⟨a, b, h, e, e'⟩ => ⟨_, _, glued_mirror_iff.1 h, e, e'⟩,
      fun ⟨a, b, h, e, e'⟩ => ⟨reverseSide a, reverseSide b, glued_mirror_iff.2 ?_, e, e'⟩⟩
    simpa using h
  rw [Linked, Linked, key]

/-- Reversal keeps two walls in each part. -/
theorem HasTwoWalls.mirror (h : G.HasTwoWalls M) : G.mirror.HasTwoWalls M := fun f => by
  obtain ⟨a, b, hab, ha, hb, wa, wb⟩ := h f
  exact ⟨reverseSide a, reverseSide b, fun e => hab (reverseSide.injective e),
    linked_mirror_iff.2 ha, linked_mirror_iff.2 hb,
        by rw [mirror_side, reverseSide_reverseSide]; exact wa,
    by rw [mirror_side, reverseSide_reverseSide]; exact wb⟩

/-- A labelling of tails gives one of the reversed gluing, by heads. -/
theorem IsLabelling.mirror {V : Type*} {v : F × Fin 3 → V} (hv : G.IsLabelling M v) :
    G.mirror.IsLabelling M fun d => v (nextSide (reverseSide d)) := fun a b h => by
  simp only [reverseSide_nextSide, nextSide_nextSide_nextSide]
  exact (hv _ _ (glued_mirror_iff.1 h).symm).symm

/-- A height gives one of the reversed gluing. -/
theorem IsHeight.mirror {r : F × Fin 3 → ℤ} (hr : G.IsHeight r) :
    G.mirror.IsHeight fun d => -r (nextSide (reverseSide d)) := fun a b h => by
  simp only [reverseSide_nextSide, nextSide_nextSide_nextSide]
  exact neg_lt_neg (hr _ _ (glued_mirror_iff.1 h).symm)

/-- Reversal negates the skew adjacency matrix. -/
theorem skewAdjacency_mirror (i j : E) :
    G.mirror.skewAdjacency i j = -G.skewAdjacency i j := by
  have key : ∀ i j, G.mirror.cornerCount i j = G.cornerCount j i := fun i j => by
    let φ : Equiv.Perm (F × Fin 3) :=
      Equiv.prodCongr (Equiv.refl F) ((Equiv.addRight (1 : Fin 3)).trans (Equiv.neg _))
    have h : {p : F × Fin 3 | G.mirror.side p.1 (p.2 + 1) = i ∧ G.mirror.side p.1 p.2 = j} =
        φ ⁻¹' {p | G.side p.1 (p.2 + 1) = j ∧ G.side p.1 p.2 = i} := by
      ext ⟨f, n⟩
      simp [mirror, reverseSide, φ, and_comm]
    simp only [cornerCount]
    rw [h, Set.ncard_preimage_of_injective_subset_range φ.injective (by simp)]
  simp [skewAdjacency, key]

/-- The reverse of a rotated triple. -/
theorem reverse_isRotation {s t : Fin 3 → E} (h : IsRotation s t) :
    IsRotation (fun n => s (-n)) fun n => t (-n) := by
  obtain ⟨d, hd⟩ := h
  exact ⟨-d, fun n => (hd (-n)).trans (congrArg t (by rw [neg_add, neg_neg]))⟩

/-- Reversal of a diagonal exchange. -/
theorem IsFlip.mirror {i : E} (h : G.IsFlip G' i) : G.mirror.IsFlip G'.mirror i := by
  classical
  obtain ⟨j, k, l, m, T₁, T₂, π, hne, h₁, h₂, h₁', h₂', hf⟩ := h
  have side_eq : ∀ (H : TriangleGluing E F) f, H.mirror.side f = fun n => H.side f (-n) :=
    fun H f => rfl
  have key : ∀ {s : Fin 3 → E} {x y z : E}, IsRotation s ![x, y, z] →
      IsRotation (fun n => s (-n)) ![y, x, z] := by
    rintro s x y z h
    obtain ⟨d, hd⟩ := reverse_isRotation h
    refine ⟨d + 1, fun n => (hd n).trans ?_⟩
    have : ∀ (q : Fin 3), (![x, y, z] : Fin 3 → E) (-q) = ![y, x, z] (q + 1) := fun q => by
      fin_cases q <;> rfl
    exact (this _).trans (congrArg _ (add_assoc n d 1))
  refine ⟨m, l, k, j, T₁, T₂, (Equiv.swap T₁ T₂).trans π, hne, ?_, ?_, ?_, ?_, fun f e₁ e₂ => ?_⟩
  · rw [side_eq]; exact key h₁
  · rw [side_eq]; exact key h₂
  · rw [side_eq, Equiv.trans_apply, Equiv.swap_apply_left]; exact key h₂'
  · rw [side_eq, Equiv.trans_apply, Equiv.swap_apply_right]; exact key h₁'
  · rw [side_eq, side_eq, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne e₁ e₂]
    exact reverse_isRotation (hf f e₁ e₂)

/-- Reversal of a sequence of exchanges. -/
theorem FlipPath.mirror (h : FlipPath M G G') : FlipPath M G.mirror G'.mirror :=
  Relation.ReflTransGen.lift TriangleGluing.mirror
    (fun _ _ ⟨i, hi, h⟩ => ⟨i, hi, h.mirror⟩) _ _ h

/-- With a height, no corner comes back to itself on turning about its vertex. -/
theorem IsHeight.not_transGen {r : F × Fin 3 → ℤ} (hr : G.IsHeight r) (c : F × Fin 3) :
    ¬Relation.TransGen G.NextCorner c c := fun h => by
  suffices ∀ c d, Relation.TransGen G.NextCorner c d → r (nextSide c) < r (nextSide d) from
    lt_irrefl _ (this c c h)
  intro c d h
  have step : ∀ c d, G.NextCorner c d → r (nextSide c) < r (nextSide d) := fun c d h =>
    hr c (nextSide d) ⟨h.2.symm, h.1.symm, trivial⟩
  induction h with
  | single h => exact step _ _ h
  | tail _ h ih => exact ih.trans (step _ _ h)

/-- If no corner comes back to itself on turning about its vertex, there is a height. -/
theorem exists_height [Finite F] (h : ∀ c, ¬Relation.TransGen G.NextCorner c c) :
    ∃ r, G.IsHeight r := by
  refine ⟨fun d => ({p | Relation.TransGen G.NextCorner p (nextSide (nextSide d))} :
    Set (F × Fin 3)).ncard, fun a b hab => ?_⟩
  have step : G.NextCorner a (nextSide (nextSide b)) := by
    have hb : ((nextSide (nextSide b)).1, (nextSide (nextSide b)).2 + 1) = b :=
      nextSide_nextSide_nextSide b
    refine ⟨?_, fun e => hab.1 (e.symm.trans hb)⟩
    rw [congrArg (fun p : F × Fin 3 => G.side p.1 p.2) hb]
    exact hab.2.1.symm
  simp only [nextSide_nextSide_nextSide]
  refine Int.ofNat_lt.2 (Set.ncard_lt_ncard ?_ (Set.toFinite _))
  exact ⟨fun p hp => hp.tail step, fun hsub => h a (hsub (Relation.TransGen.single step))⟩

variable [Finite F]

/-- The last dart of the fan at the tail of each dart labels the vertices of the cut surface, and
separates the sides on walls by their heads. -/
theorem IsHeight.exists_endLabelling {r : F × Fin 3 → ℤ} (hr : G.IsHeight r)
    (hM : M ⊆ {e | G.IsInteriorEdge e}) :
    ∃ v : F × Fin 3 → F × Fin 3, G.IsLabelling M v ∧
      ∀ w, G.side w.1 w.2 ∉ M → v (nextSide w) = nextSide w := by
  classical
  have : IsStrictOrder (F × Fin 3) fun a b => r b < r a :=
    { irrefl := fun _ => lt_irrefl _, trans := fun _ _ _ h h' => h'.trans h }
  have wf : WellFounded fun a b : F × Fin 3 => r b < r a :=
    Finite.wellFounded_of_trans_of_irrefl _
  let v : F × Fin 3 → F × Fin 3 := wf.fix fun d rec =>
    if hd : G.side (nextSide (nextSide d)).1 (nextSide (nextSide d)).2 ∈ M then
      rec (exists_glued hM hd).choose (by
        have := hr _ _ ((exists_glued hM hd).choose_spec.mono (Set.subset_univ M))
        rwa [nextSide_nextSide_nextSide] at this)
    else d
  have hv : ∀ d, v d = if hd : G.side (nextSide (nextSide d)).1 (nextSide (nextSide d)).2 ∈ M then
      v (exists_glued hM hd).choose else d := fun d => wf.fix_eq _ d
  refine ⟨v, fun a b hab => ?_, fun w hw => ?_⟩
  · have hd : G.side (nextSide (nextSide (nextSide a))).1
        (nextSide (nextSide (nextSide a))).2 ∈ M := by
      rw [nextSide_nextSide_nextSide]; exact hab.2.2
    rw [hv (nextSide a), dif_pos hd]
    exact congrArg v (Glued.unique (by simpa only [nextSide_nextSide_nextSide] using
      (exists_glued hM hd).choose_spec) hab)
  · rw [hv, dif_neg (by rwa [nextSide_nextSide_nextSide])]

end Canon.TriangleGluing
