/-
Two flips of disjoint parts of a 2-cell in either order.
-/
import Canon.Lemmas.SpineCalculus.PolygonFlips.Steps
import Canon.ThreeDIndex.Invariance.Proofs.Classification.Agree
import Canon.ThreeDIndex.Invariance.Proofs.Layering.Exchange
import Canon.ThreeDIndex.Invariance.Proofs.Lift.Basic

/-!
# The square step

When two consecutive flips of a layout on an orbit of 2-cells are flips of disjoint parts, their
quadrilaterals have no common triangle, so the two tetrahedra of a bridge over them can be laid in
either order: a triangulation laid out by the layout is laid out by the one with the two flips in
the other order.

## Main results

* `SpineCalculus.isLayered_swap`: two tetrahedra without a common side change places.
* `SpineCalculus.IsLaidOut.square`: the square step keeps the triangulation.
-/

noncomputable section

open Set Function Hyperbolic Hyperbolic.CompleteStructure Hyperbolic.SiteCells TuraevViro
  TuraevViro.GluedTetrahedra
open SpineCalculus.EpsteinPenner
open scoped Manifold MatrixGroups OnePoint Classical

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {S : CompleteStructure ↥((𝓡∂ 3).interior M)}

section Layers

variable {T : GluedTetrahedra M} {v : T.Lift S → Fin 4 → OnePoint ℂ}
  (hv : ∀ L : T.Lift S, L.HasIdealVertices (v L))
include hv

/-- Glued lifts have three vertices in common. -/
theorem three_le_ncard_inter {L L' : T.Lift S} {b : Fin 4} (hL : Injective (v L))
    (hg : L.IsGlued b L') : 3 ≤ (range (v L) ∩ range (v L')).ncard := by
  refine le_trans (le_of_eq ?_) (ncard_le_ncard (s := v L '' {a | a ≠ b}) ?_
    ((finite_range _).inter_of_left _))
  · rw [ncard_image_of_injective _ hL, ncard_eq_toFinset_card', toFinset_ofPred,
      Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ b)]
    rfl
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨mem_range_self a, _, vert_eq_of_isGlued hv hg ha⟩

omit hv in
/-- Two exchanges of exposed sides that do not meet commute. -/
theorem sdiff_union_exchange {α : Type*} {X a b A B : Set α} (hA : Disjoint A b) (hB : Disjoint B
    a) :
    ((X \ a) ∪ A) \ b ∪ B = ((X \ b) ∪ B) \ a ∪ A := by
  rw [union_sdiff_distrib, union_sdiff_distrib, sdiff_sdiff_comm, hA.sdiff_eq_left,
    hB.sdiff_eq_left, union_right_comm]

/-- **Two tetrahedra without a common side change places in a layering.** -/
theorem isLayered_swap {F : Set (OnePoint ℂ)} {X Y : Set (T.Lift S × Fin 4)}
    {pre post : List (T.Lift S)} {L N : T.Lift S}
    (h : IsLayered v F X (pre ++ L :: N :: post) Y)
    (hLN : (range (v L) ∩ range (v N)).ncard < 3) :
    IsLayered v F X (pre ++ N :: L :: post) Y := by
  induction pre generalizing X with
  | cons K pre ih =>
    cases h with
    | cons hX hs hs' ha hg hg' hrest => exact .cons hX hs hs' ha hg hg' (ih hrest)
  | nil =>
    cases h with
    | @cons _ _ _ _ s s' a a' hX hs hs' ha hg hg' hrest =>
      cases hrest with
      | @cons _ _ _ _ t t' c c' hX₁ ht ht' hc hk hk' hrest =>
        have hLi := (injective_and_range_subset_of_isGluedSide hX hs hs' ha hg hg').1
        have hNi := (injective_and_range_subset_of_isGluedSide hX₁ ht ht' hc hk hk').1
        have hnot : ∀ {u : T.Lift S × Fin 4}, u.1.IsGlued u.2 N → u.1 ≠ L := by
          rintro u hu rfl
          exact not_le.2 hLN (three_le_ncard_inter hv hLi hu)
        have hnot' : ∀ {u : T.Lift S × Fin 4}, u.1.IsGlued u.2 L → u.1 ≠ N := by
          rintro u hu rfl
          exact not_le.2 hLN (inter_comm _ _ ▸ three_le_ncard_inter hv hNi hu)
        obtain ⟨htX, hts⟩ := ht.resolve_right fun h => hnot hk.1 h.1
        obtain ⟨htX', hts'⟩ := ht'.resolve_right fun h => hnot hk'.1 h.1
        have hside : ∀ {K : T.Lift S} {z w w' : T.Lift S × Fin 4} {e e' : Fin 4},
            IsGluedSide v w (K, e) → IsGluedSide v w' (K, e') →
              z ∈ ({w, w'} : Set _) ∪ {x | x.1 = K ∧ x.2 ≠ e ∧ x.2 ≠ e'} →
                sideVertices v z ⊆ range (v K) := by
          rintro K z w w' e e' h h' ((rfl | rfl) | ⟨rfl, -⟩)
          exacts [h.2.2 ▸ image_subset_range _ _, h'.2.2 ▸ image_subset_range _ _,
            image_subset_range _ _]
        refine .cons hX htX htX' hc hk hk'
          (.cons (isPolygonTriangulation_exchange hX hX₁
            (isPolygonTriangulation_of_isLayered hrest).1
            (insert_subset hs (singleton_subset_iff.2 hs'))
            (insert_subset ⟨htX, hts⟩ (singleton_subset_iff.2 ⟨htX', hts'⟩))
            (fun z hz => hside hg hg' hz) (fun z hz => hside hk hk' hz) (finite_range _) (by omega))
            (.inl ⟨hs, ?_⟩) (.inl ⟨hs', ?_⟩) ha hg hg' ?_)
        · rintro (rfl | rfl)
          exacts [hts (.inl rfl), hts' (.inl rfl)]
        · rintro (rfl | rfl)
          exacts [hts (.inr rfl), hts' (.inr rfl)]
        · refine sdiff_union_exchange ?_ ?_ ▸ hrest
          · rw [disjoint_left]
            rintro x ⟨e, -⟩ (rfl | rfl)
            exacts [hnot hk.1 e, hnot hk'.1 e]
          · rw [disjoint_left]
            rintro x ⟨e, -⟩ (rfl | rfl)
            exacts [hnot' hg.1 e, hnot' hg'.1 e]

/-- A bridge allows the same exchange. -/
theorem isBridge_swap {P P' : Set (OnePoint ℂ)} {pre post : List (T.Lift S)} {L N : T.Lift S}
    (h : IsBridge v P P' (pre ++ L :: N :: post))
    (hLN : (range (v L) ∩ range (v N)).ncard < 3) :
    IsBridge v P P' (pre ++ N :: L :: post) :=
  isLayered_swap hv h hLN

end Layers

namespace Filling

variable {ι : Type*}

/-- A list cut at one of its entries gives the pairs of neighbours on the two sides. -/
theorem zipWith_tail_append {α β : Type*} (f : α → α → β) (l : List α) (A : α) (m : List α) :
    List.zipWith f (l ++ A :: m) (l ++ A :: m).tail =
      List.zipWith f (l ++ [A]) (l ++ [A]).tail ++ List.zipWith f (A :: m) m := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil => simp
    | cons y l => simpa using ih

/-- The quadrilaterals of the flips of a layout on a 2-cell from its triangulations. -/
theorem IsLayout.map_quadSet {C : Sites ι} {L : Layout ι} (hL : IsLayout C L) {F : Finset ι}
    (hF : IsTwoCell C F) :
    (List.range (L.len F)).map (fun j => quadSet (L.flip F j)) =
      List.zipWith PolygonFlips.flipPoints (L.stageList F) (L.stageList F).tail := by
  refine List.ext_getElem (by simp [Layout.stageList]) fun j hj _ => ?_
  simp only [Layout.stageList, List.getElem_map, List.getElem_range, List.getElem_zipWith,
    List.getElem_tail]
  exact (hL.isFlip F hF j (by simpa using hj)).biUnion_sdiff.symm

end Filling

variable {k : ℕ} {g : Fin k → SL(2, ℂ)} {hS : S.IsOriented} {m l : Fin k → S.Γ} {a b : Fin k → ℂ}
  {h : S.IsCuspCoordinates m l g a b} {hk : 0 < k} {R : Space → Finset (Fin 4 → CuspSite hS g)}
  {L L' : Filling.Layout (CuspSite hS g)} {T : GluedTetrahedra M}
  {v : T.Lift S → Fin 4 → OnePoint ℂ}

/-- **The square step.** Two layouts that differ on one orbit of 2-cells in the order of two flips
of disjoint parts lay out the same triangulations. -/
theorem IsLaidOut.square (hT : IsLaidOut h hk R L T v) (hL : IsChoiceLayout h hk R L)
    (hL' : IsChoiceLayout h hk R L') {F₀ : Finset (CuspSite hS g)}
    (hF₀ : Filling.IsTwoCell (cuspSites (hΓ := hS) hk h) F₀) (hagree : L.AgreeOff S.Γ F₀ L')
    {A B C D : PolygonFlips.Triangles (CuspSite hS g)}
    {p r : List (PolygonFlips.Triangles (CuspSite hS g))}
    (hsq : PolygonFlips.IsSquare A B C D) (hp : L.stageList F₀ = p ++ A :: B :: D :: r)
    (hp' : L'.stageList F₀ = p ++ A :: C :: D :: r) : IsLaidOut h hk R L' T v := by
  obtain ⟨-, hbelow, habove, hoff⟩ := hagree
  refine ⟨hT.isRealised, fun F hF => ?_⟩
  obtain ⟨list, hlist, hmap⟩ := hT.bridge F hF
  rw [hbelow, habove]
  by_cases e : ∃ γ : S.Γ, F₀.image (γ • ·) = F
  swap
  · obtain ⟨e₁, e₂, -⟩ := hoff F (not_exists.1 e)
    exact ⟨list, hlist, by rw [e₁, e₂]; exact hmap⟩
  obtain ⟨γ, rfl⟩ := e
  set f : Finset (CuspSite hS g) → Set (OnePoint ℂ) :=
    fun Q => cuspPoint hS g '' (Q.image (γ • ·) : Finset (CuspSite hS g)) with hf
  have key : ∀ {L₁ : Filling.Layout (CuspSite hS g)}, IsChoiceLayout h hk R L₁ →
      ((List.range (L₁.len (F₀.image (γ • ·)))).map
        fun j => cuspPoint hS g '' Filling.quadSet (L₁.flip (F₀.image (γ • ·)) j)) =
      (List.zipWith PolygonFlips.flipPoints (L₁.stageList F₀) (L₁.stageList F₀).tail).map f := by
    intro L₁ hL₁
    obtain ⟨-, -, e₃, e₄, -⟩ := hL₁.isEquivariant.twoCell γ F₀ hF₀
    rw [e₃, ← hL₁.isLayout.map_quadSet hF₀, List.map_map]
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_apply, hf]
    refine congrArg (fun Q : Finset (CuspSite hS g) => cuspPoint hS g '' (Q : Set (CuspSite hS g)))
        ?_
    ext u
    simp [Filling.quadSet, e₄, eq_comm]
  obtain ⟨hAB, hBD⟩ := hsq.flipPoints_eq
  rw [key hL, hp, Filling.zipWith_tail_append] at hmap
  rw [key hL', hp', Filling.zipWith_tail_append]
  simp only [List.zipWith_cons_cons, List.map_append, List.map_cons] at hmap ⊢
  obtain ⟨pre, rest, rfl, hpre, hrest⟩ := List.map_eq_append_iff.1 hmap
  obtain ⟨X, rest, rfl, hX, hrest⟩ := List.map_eq_cons_iff.1 hrest
  obtain ⟨Y, post, rfl, hY, hpost⟩ := List.map_eq_cons_iff.1 hrest
  refine ⟨pre ++ Y :: X :: post, isBridge_swap hT.isRealised.hasIdealVertices hlist ?_, ?_⟩
  · rw [hX, hY]
    have hinj := (EpsteinPenner.cuspPoint_injective (hΓ := hS) h).comp (MulAction.injective γ)
    simp only [hf, Finset.coe_image, ← image_comp]
    rw [← image_inter hinj, ncard_image_of_injective _ hinj, ← Finset.coe_inter, ncard_coe_finset]
    exact hsq.card_flipPoints_inter_lt
  · simp only [List.map_append, List.map_cons, hpre, hX, hY, hpost, ← hAB, ← hBD]

end SpineCalculus

end
