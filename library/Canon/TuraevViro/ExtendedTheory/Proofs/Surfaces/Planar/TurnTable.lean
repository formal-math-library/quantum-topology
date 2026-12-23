/-
The turns between the spine edges at a vertex, read from a list of angles.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.ArcSpineMaps

/-!
# Tables of turns

When the spine darts at a vertex are listed in the order of their angles from some direction, the
rotation leads from each to the next in the list, and from the last to the first, before meeting
another spine dart.

## Main definitions

* `TuraevViro.Surfaces.IsTurn`: the rotation leads to a dart before any other spine dart.

## Main results

* `TuraevViro.Surfaces.IsStraight.isTurn_of_sorted`,
  `TuraevViro.Surfaces.IsStraight.isTurn_last`: the turns along a sorted list.
* `TuraevViro.Surfaces.IsCutThrough.isTurn_pair`: the turns at the other vertices.
-/

open Function Set BordismB PreAbstractSimplicialComplex ShortProofs.TuraevViroExtended
open scoped Manifold

noncomputable section

namespace TuraevViro.Surfaces

/-- The rotation of `M` leads from `d` to `d'` before any other dart over `Γ`. -/
def IsTurn {D V E F : Type*} [Finite D] (M : CombinatorialMapB D V E F) (Γ : Set E) (d d' : D) :
    Prop :=
  ∃ n, M.rot^[n + 1] d = d' ∧ ∀ m < n, M.edge (M.rot^[m + 1] d) ∉ Γ

namespace IsStraight

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X} {p : Fin T.numVertices → ℂ}
  {ι : Type} {P : Set (Fin 3 → Fin T.numVertices)} {m : ι → Fin T.numVertices}
  (h : IsStraight T p) (D : DiscClosure T.complex.toPreAbstractSimplicialComplex P m)
  (hP : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → {a, b, c} ∈ T.faces →
    (![a, b, c] ∈ P ↔ 0 < area p a b c))
  {Γ : Set T.complex.toPreAbstractSimplicialComplex.OrdEdge} {x : Fin T.numVertices}
  {l : List T.complex.toPreAbstractSimplicialComplex.Dart} {r : ℂ} (hr : r ≠ 0)
  (hl : l.Pairwise fun a b => turn (chord p a / r) < turn (chord p b / r))
  (hfst : ∀ e ∈ l, e.1.1 = x) (hmem : ∀ e, e.edge ∈ Γ → e.1.1 = x → e ∈ l)
include h hP hr hl hfst hmem

/-- **The next in the list.** -/
theorem isTurn_of_sorted [Finite T.complex.toPreAbstractSimplicialComplex.Dart] {i : ℕ}
    (hi : i + 1 < l.length) : IsTurn D.toMap Γ l[i] l[i + 1] := by
  have hlt := List.pairwise_iff_getElem.1 hl
  refine h.exists_next_of_turn_le D hP (Z := {e | e.edge ∈ Γ})
    ((hfst _ (List.getElem_mem _)).trans (hfst _ (List.getElem_mem _)).symm) (fun e => ?_)
    fun e he hev hne => ?_
  · have := hlt i (i + 1) (by omega) hi (Nat.lt_succ_self i)
    rw [e] at this
    exact lt_irrefl _ this
  obtain ⟨j, hj, rfl⟩ :=
    List.mem_iff_getElem.1 (hmem e he (hev.trans (hfst _ (List.getElem_mem _))))
  rw [h.turn_chord_div l[i] l[i + 1] hr, h.turn_chord_div l[i] l[j] hr, turnBetween, turnBetween]
  have h1 := hlt i (i + 1) (by omega) hi (Nat.lt_succ_self i)
  rw [if_pos h1.le]
  obtain ⟨ha, -⟩ := turn_mem (chord p l[j] / r)
  obtain ⟨-, hb⟩ := turn_mem (chord p l[i + 1] / r)
  rcases lt_trichotomy j i with h2 | rfl | h2
  · rw [if_neg (hlt j i hj (by omega) h2).not_ge]
    linarith
  · exact absurd rfl hne
  · rw [if_pos (hlt i j (by omega) hj h2).le]
    rcases (Nat.succ_le_of_lt h2).lt_or_eq with h3 | rfl
    · linarith [hlt (i + 1) j hi hj h3]
    · exact le_rfl

/-- **From the last to the first.** -/
theorem isTurn_last [Finite T.complex.toPreAbstractSimplicialComplex.Dart] {i : ℕ}
    (hi : i + 1 = l.length) (hi0 : 0 < i) : IsTurn D.toMap Γ l[i] l[0] := by
  have hlt := List.pairwise_iff_getElem.1 hl
  refine h.exists_next_of_turn_le D hP (Z := {e | e.edge ∈ Γ})
    ((hfst _ (List.getElem_mem _)).trans (hfst _ (List.getElem_mem _)).symm) (fun e => ?_)
    fun e he hev hne => ?_
  · have := hlt 0 i (by omega) (by omega) hi0
    rw [e] at this
    exact lt_irrefl _ this
  obtain ⟨j, hj, rfl⟩ :=
    List.mem_iff_getElem.1 (hmem e he (hev.trans (hfst _ (List.getElem_mem _))))
  rw [h.turn_chord_div l[i] l[0] hr, h.turn_chord_div l[i] l[j] hr, turnBetween, turnBetween]
  rw [if_neg (hlt 0 i (by omega) (by omega) hi0).not_ge]
  rcases lt_trichotomy j i with h2 | rfl | h2
  · rw [if_neg (hlt j i hj (by omega) h2).not_ge]
    rcases Nat.eq_zero_or_pos j with rfl | h3
    · exact le_rfl
    · linarith [hlt 0 j (by omega) hj h3]
  · exact absurd rfl hne
  · omega

end IsStraight

variable {n k N : ℕ} {M : BordismB.ClosedOrientedManifold 1}
  {S : BordismB (BordismB.ClosedOrientedManifold.empty 1) M}
  {ℓ : Fin n → ℝ → M.carrier} {γ : Fin k → ℝ → S.carrier} {κ : Type} {q : κ → M.carrier}
  {U : SurfaceTriangulation false S q} {φ : Fin (n * N) → Fin U.triangulation.numVertices}
  {v : Fin k → ℕ → Fin U.triangulation.numVertices}
  (hcut : IsCutThrough U ℓ γ N φ v) {st en : Fin k → Fin n} (hap : IsApart φ v st en)
  (hN : 2 < N) {A : Finset (Fin k)} {p : Fin U.triangulation.numVertices → ℂ}
  (hstr : IsStraight U.triangulation p)
  (hP : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → {a, b, c} ∈ U.triangulation.faces →
    (U.triangulation.IsPositiveOrdering S.orientation ![a, b, c] ↔ 0 < area p a b c))
  {d d' : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart}
  (hd : d.edge ∈ spineEdges U φ v A) (hd' : d'.edge ∈ spineEdges U φ v A)
  (hv : d'.1.1 = d.1.1) (hne : d' ≠ d)
include hcut hap hN hstr hP hd hd' hv hne

/-- At an unmarked vertex of a loop or inside an arc the rotation leads from one spine dart to
the other. -/
theorem IsCutThrough.isTurn_pair (h : ∀ j, d.1.1 ≠ φ (finProdFinEquiv (j, ⟨0, by omega⟩))) :
    IsTurn U.closure.toMap (spineEdges U φ v A) d d' := by
  have hx : ∃ x₁ x₂, ∀ e : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
      e.edge ∈ spineEdges U φ v A → e.1.1 = d.1.1 → e.1.2 = x₁ ∨ e.1.2 = x₂ := by
    rcases (hcut.onSpine_iff hap hN _).1 ⟨d, rfl, hd⟩ with ⟨m, hm⟩ | ⟨i, -, b, hb0, hb, hx⟩
    · obtain ⟨⟨j, a₁⟩, rfl⟩ := finProdFinEquiv.surjective m
      obtain ⟨a, rfl⟩ := stepSucc_bijective.2 a₁
      refine ⟨φ (finProdFinEquiv (j, stepSucc (stepSucc a))), φ (finProdFinEquiv (j, a)),
        fun e he hev => ?_⟩
      rcases hcut.edge_mem_at_loop hap (by omega) he (hev.trans hm.symm) with
        e1 | e1 | ⟨_, -, e0, -⟩
      · exact Or.inl e1
      · exact Or.inr e1
      · exact absurd (hm.symm.trans (by rw [e0])) (h j)
    · exact ⟨v i (b + 1), v i (b - 1), fun e he hev =>
        edge_mem_at_inner hap he hb0 hb (hev.trans hx)⟩
  obtain ⟨x₁, x₂, hx⟩ := hx
  refine hstr.exists_next_of_turn_le U.closure hP (Z := {e | e.edge ∈ spineEdges U φ v A}) hv hne
    fun e he hev hne' => ?_
  have key : ∀ b, b.1.1 = d.1.1 → b ≠ d → b.1.2 ≠ d.1.2 := fun b h1 h2 h3 =>
    h2 (Subtype.ext (Prod.ext h1 h3))
  have : d' = e := by
    refine Subtype.ext (Prod.ext (hv.trans hev.symm) ?_)
    rcases hx d hd rfl with h0 | h0 <;> rcases hx d' hd' hv with h' | h' <;>
      rcases hx e he hev with h'' | h'' <;>
      first
        | exact h'.trans h''.symm
        | exact absurd (h'.trans h0.symm) (key d' hv hne)
        | exact absurd (h''.trans h0.symm) (key e hev hne')
  rw [this]

end TuraevViro.Surfaces
