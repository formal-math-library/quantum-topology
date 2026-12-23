/-
Maximal markings with distinguished edges and their seam form.
-/
import Canon.Surface.LegoGraph
import Canon.Lemmas.BordismPresentation.Markings.Diagram
import Canon.Lemmas.BordismPresentation.Markings.Lego.Joined
import Canon.Lemmas.FurtherTheory.LegoGraph.EdgeChoice

/-!
# Seam form and distinguished edges

A maximal marking in which all pieces are trinions gives on each piece a parametrisation by the
standard trinion, its tripod being marked on the edge to the first circle.  Its seam form keeps
the images of the standard seams.  The distinguished edge of a piece is recorded by the seam
opposite to it.

* Every family of parametrisations of the pieces has a standard marking as seam form.
* A standard marking with any choice of one seam in each piece comes from such a family, and that
  choice pins down what each parametrisation does to every seam.
* Any two choices for one standard marking differ by finitely many changes in one piece, that is
  by Z-moves: forgetting the distinguished edges identifies exactly the Z-orbits.
-/

open scoped Manifold ContDiff
open Set Surface Surface.Planar
open BordismPresentation BordismPresentation.Markings

noncomputable section

namespace FurtherTheory.LegoGraph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {M : Marking X}

/-- A choice of distinguished edges for a marking: in each pair of pants one seam, the one
opposite to the distinguished edge. -/
def IsEdgeChoice (M : Marking X) (F : Set (Set S)) : Prop :=
  F ⊆ M.seams ∧ ∀ P, IsPants M P → ∃! A, A ∈ F ∧ A ∈ seamsIn M.seams P

/-- The change of the distinguished edge of one pair of pants, as a Z-move makes it. -/
def IsEdgeRotation (M : Marking X) (F F' : Set (Set S)) : Prop :=
  IsEdgeChoice M F ∧ IsEdgeChoice M F' ∧
    ∃ P, IsPants M P ∧ F \ seamsIn M.seams P = F' \ seamsIn M.seams P

/-- A seam of one pair of pants is no seam of another. -/
theorem notMem_seamsIn_of_ne {P Q : Set S} (hP : IsPants M P) (hQ : IsPants M Q) (hne : P ≠ Q)
    {A : Set S} (hA : A ∈ seamsIn M.seams P) : A ∉ seamsIn M.seams Q := fun hA' =>
  hne ((existsUnique_pants_of_seam M hA.1).unique ⟨hP, hA.2⟩ ⟨hQ, hA'.2⟩)

/-- Any parametrisations of the pieces of a cut system by the standard trinion, marked points to
marked points, have a standard marking as seam form, in which they are standard charts. -/
theorem exists_seamForm {C : Set (Set S)} {V : Set S} (hfin : C.Finite)
    (hcurve : ∀ c ∈ C, IsSimpleClosedCurve c) (hdisj : C.Pairwise Disjoint)
    (hbd : ∀ c ∈ C, Disjoint c (I.boundary S)) (hV : V ⊆ ⋃₀ C)
    (huniq : ∀ c ∈ C, ∃! p, p ∈ V ∧ p ∈ c) (φ : Set S → ℂ → S)
    (hφ : ∀ P, IsCutComponent I C P → IsPieceChart X C (V ∪ X.markedPoints) 2 pantsHoles (φ P) ∧
      φ P '' openHoledDisc 2 pantsHoles = P) :
    ∃ M : Marking X, M.curves = C ∧ M.points = V ∧ M.IsStandard ∧
      ∀ P, IsCutComponent I C P → M.IsStandardChart (φ P) := by
  set G : Set (Set S) :=
    ⋃ (P) (_ : IsCutComponent I C P), (fun s => φ P '' s) '' standardSeams with hG
  have hin : ∀ P, IsCutComponent I C P →
      seamsIn G (φ P '' openHoledDisc 2 pantsHoles) = (fun s => φ P '' s) '' standardSeams := by
    intro P hP
    refine Subset.antisymm ?_ ?_
    · rintro A ⟨hA, x, hxA, hxP⟩
      obtain ⟨Q, hQ, s, hs, rfl⟩ := mem_iUnion₂.1 hA
      suffices e : Q = P by
        subst e
        exact mem_image_of_mem _ hs
      rw [(hφ P hP).2] at hxP
      rcases (chart_seam (hφ Q hQ).1 (hφ Q hQ).2 isPantsSeams_standardSeams hs).1 hxA with h | h
      · exact ((eq_or_disjoint hQ hP).resolve_right fun hd => disjoint_left.1 hd hxP h).symm
      · exfalso
        have hr := mem_region.1 (subset_region hP hxP)
        rcases h with h | h
        · obtain ⟨c, hc, hxc⟩ := hV h
          exact hr.2 c hc hxc
        · exact hr.1 (X.markedPoints_subset h)
    · rintro _ ⟨s, hs, rfl⟩
      refine ⟨mem_iUnion₂.2 ⟨P, hP, mem_image_of_mem _ hs⟩, ?_⟩
      rw [(hφ P hP).2]
      exact (chart_seam (hφ P hP).1 (hφ P hP).2 isPantsSeams_standardSeams hs).2.2
  have hpiece : ∀ x ∈ (I.boundary S ∪ ⋃₀ C)ᶜ, ∃ P, IsCutComponent I C P ∧ x ∈ P := fun x hx =>
    ⟨_, ⟨x, hx, rfl⟩, mem_connectedComponentIn hx⟩
  have hmeet : ∀ A ∈ G, (A ∩ (I.boundary S ∪ ⋃₀ C)ᶜ).Nonempty := fun A hA => by
    obtain ⟨P, hP, s, hs, rfl⟩ := mem_iUnion₂.1 hA
    obtain ⟨y, hy, hyP⟩ := (chart_seam (hφ P hP).1 (hφ P hP).2 isPantsSeams_standardSeams hs).2.2
    exact ⟨y, hy, subset_region hP hyP⟩
  refine ⟨⟨C, V, G, hfin, hcurve, hdisj, hbd, hV, huniq, fun x hx => ?_, hmeet⟩, rfl, rfl,
    fun x hx => ?_, fun P hP => ⟨(hφ P hP).1, hin P hP⟩⟩
  · obtain ⟨P, hP, hxP⟩ := hpiece x hx
    exact ⟨φ P, standardSeams, (hφ P hP).1, (hφ P hP).2.symm ▸ hxP, isPantsSeams_standardSeams,
      hin P hP⟩
  · obtain ⟨P, hP, hxP⟩ := hpiece x hx
    exact ⟨φ P, ⟨(hφ P hP).1, hin P hP⟩, (hφ P hP).2.symm ▸ hxP⟩

/-- Every choice of distinguished edges on a standard marking is that of parametrisations of the
pieces, and it fixes what they do to all seams. -/
theorem exists_charts_of_edgeChoice [FiniteDimensional ℝ E] (hM : M.IsStandard) {F : Set (Set S)}
    (hF : IsEdgeChoice M F) {P : Set S} (hP : IsPants M P) :
    ∃ φ, M.IsStandardChart φ ∧ φ '' openHoledDisc 2 pantsHoles = P ∧
      φ '' segment ℝ rightPoint outerPoint ∈ F ∧
      ∀ ψ, M.IsStandardChart ψ → ψ '' openHoledDisc 2 pantsHoles = P →
        ψ '' segment ℝ rightPoint outerPoint ∈ F → ∀ s ∈ standardSeams, ψ '' s = φ '' s := by
  obtain ⟨y, hy⟩ := (isConnected_of_isCutComponent hP).nonempty
  obtain ⟨χ, hχ, hyχ⟩ := hM y (subset_region hP hy)
  have hχP : χ '' openHoledDisc 2 pantsHoles = P :=
    (eq_connectedComponentIn_of_mem hχ.1.2.2.1 hyχ).trans
      (eq_connectedComponentIn_of_mem hP hy).symm
  obtain ⟨A, ⟨hAF, hA⟩, hu⟩ := hF.2 P hP
  obtain ⟨φ, hφ, hφP, hφA⟩ := exists_chart_opposite hχ (hχP.symm ▸ hA)
  refine ⟨φ, hφ, hφP.trans hχP, hφA.symm ▸ hAF, fun ψ hψ hψP hψF s hs => ?_⟩
  refine image_seam_eq_of_opposite hφ hψ ((hφP.trans hχP).trans hψP.symm) ?_ hs
  have hmem : ψ '' segment ℝ rightPoint outerPoint ∈ seamsIn M.seams P := by
    rw [← hψP, hψ.2]
    exact mem_image_of_mem (fun s => ψ '' s) (by simp [standardSeams])
  rw [hφA, hu _ ⟨hψF, hmem⟩]

/-- Every marking has a choice of distinguished edges. -/
theorem exists_edgeChoice (M : Marking X) : ∃ F, IsEdgeChoice M F := by
  have h : ∀ P, IsPants M P → ∃ A, A ∈ seamsIn M.seams P := fun P hP => by
    obtain ⟨φ, T, -, -, hT, hs⟩ := hP.exists_chart
    obtain ⟨A, B, C, -, -, -, -, -, -, rfl⟩ := hT
    exact ⟨φ '' A, hs ▸ mem_image_of_mem _ (mem_insert _ _)⟩
  choose A hA using h
  refine ⟨{a | ∃ P h, a = A P h}, fun _ ⟨P, h, e⟩ => e ▸ (hA P h).1, fun P hP =>
    ⟨A P hP, ⟨⟨P, hP, rfl⟩, hA P hP⟩, ?_⟩⟩
  rintro _ ⟨⟨Q, hQ, rfl⟩, hm⟩
  by_cases e : Q = P
  · subst e
    rfl
  · exact absurd hm (notMem_seamsIn_of_ne hQ hP e (hA Q hQ))

/-- **Z-orbits.**  Any two choices of distinguished edges for one marking are joined by changes in
one pair of pants at a time. -/
theorem edgeChoices_joined {g n : ℕ} (hS : IsOfType S g n 0) {F F' : Set (Set S)}
    (hF : IsEdgeChoice M F) (hF' : IsEdgeChoice M F') :
    Relation.ReflTransGen (IsEdgeRotation M) F F' := by
  have hsub : {P | IsPants M P ∧ F ∩ seamsIn M.seams P ≠ F' ∩ seamsIn M.seams P}.Finite :=
    (finite_isPants M hS).subset fun _ h => h.1
  induction hk : {P | IsPants M P ∧ F ∩ seamsIn M.seams P ≠ F' ∩ seamsIn M.seams P}.ncard
    using Nat.strong_induction_on generalizing F with
  | _ k ih =>
    by_cases hall : ∀ P, IsPants M P → F ∩ seamsIn M.seams P = F' ∩ seamsIn M.seams P
    · suffices F = F' by rw [this]
      ext A
      refine ⟨fun hA => ?_, fun hA => ?_⟩
      · obtain ⟨P, ⟨hP, hne⟩, -⟩ := existsUnique_pants_of_seam M (hF.1 hA)
        exact ((hall P hP).subset ⟨hA, hF.1 hA, hne⟩).1
      · obtain ⟨P, ⟨hP, hne⟩, -⟩ := existsUnique_pants_of_seam M (hF'.1 hA)
        exact ((hall P hP).symm.subset ⟨hA, hF'.1 hA, hne⟩).1
    push Not at hall
    obtain ⟨P, hP, hne⟩ := hall
    set F₁ := (F \ seamsIn M.seams P) ∪ (F' ∩ seamsIn M.seams P) with hF₁
    have hlocal : F₁ ∩ seamsIn M.seams P = F' ∩ seamsIn M.seams P := by
      rw [hF₁]
      ext A
      simp only [mem_inter_iff, mem_union, Set.mem_sdiff]
      tauto
    have hother : ∀ Q, IsPants M Q → Q ≠ P →
        F₁ ∩ seamsIn M.seams Q = F ∩ seamsIn M.seams Q := fun Q hQ hQP => by
      ext A
      refine ⟨?_, fun h => ⟨Or.inl ⟨h.1, notMem_seamsIn_of_ne hQ hP hQP h.2⟩, h.2⟩⟩
      rintro ⟨h | h, hAQ⟩
      · exact ⟨h.1, hAQ⟩
      · exact absurd h.2 (notMem_seamsIn_of_ne hQ hP hQP hAQ)
    have hchoice : IsEdgeChoice M F₁ := by
      refine ⟨union_subset (sdiff_subset.trans hF.1) (inter_subset_left.trans hF'.1),
        fun Q hQ => ?_⟩
      by_cases hQP : Q = P
      · subst hQP
        simpa only [← mem_inter_iff, hlocal] using hF'.2 Q hQ
      · simpa only [← mem_inter_iff, hother Q hQ hQP] using hF.2 Q hQ
    have hrot : IsEdgeRotation M F F₁ := ⟨hF, hchoice, P, hP, by
      rw [hF₁, union_sdiff_distrib, sdiff_idem, sdiff_eq_empty.2 inter_subset_right, union_empty]⟩
    have hss : {Q | IsPants M Q ∧ F₁ ∩ seamsIn M.seams Q ≠ F' ∩ seamsIn M.seams Q} ⊂
        {Q | IsPants M Q ∧ F ∩ seamsIn M.seams Q ≠ F' ∩ seamsIn M.seams Q} := by
      refine ⟨fun Q ⟨hQ, h⟩ => ⟨hQ, ?_⟩, fun h => (h ⟨hP, hne⟩).2 hlocal⟩
      by_cases hQP : Q = P
      · exact absurd hlocal (hQP ▸ h)
      · rwa [← hother Q hQ hQP]
    exact (ih _ (hk ▸ ncard_lt_ncard hss hsub) hchoice (hsub.subset hss.1) rfl).head hrot

variable [FiniteDimensional ℝ E] [T2Space S]

/-- A step between markings with distinguished edges: a change of the edge in one piece, or an
isotopy or one of the four moves in either direction, the edges at the end being any. -/
def IsEdgedStep (p q : Marking X × Set (Set S)) : Prop :=
  p.1.IsStandard ∧ q.1.IsStandard ∧ IsEdgeChoice p.1 p.2 ∧ IsEdgeChoice q.1 q.2 ∧
    (p.1 = q.1 ∧ IsEdgeRotation p.1 p.2 q.2 ∨ p.1.toClass = q.1.toClass ∨
      (p.1.IsTwistMove q.1 ∨ p.1.IsBraidingMove q.1 ∨ p.1.IsFusionMove q.1 ∨ p.1.IsSMove q.1) ∨
      q.1.IsTwistMove p.1 ∨ q.1.IsBraidingMove p.1 ∨ q.1.IsFusionMove p.1 ∨ q.1.IsSMove p.1)

/-- **The seam graph is the quotient by Z.**  Standard markings are joined in the graph of
elementary moves exactly when, with any distinguished edges on them, they are joined by changes
of one distinguished edge and the four moves. -/
theorem reachable_iff_edged {M M' : Marking X}
    (hM : M.IsStandard) (hM' : M'.IsStandard) {F F' : Set (Set S)} (hF : IsEdgeChoice M F)
    (hF' : IsEdgeChoice M' F') :
    (legoGraph X).Reachable ⟨M.toClass, M, rfl, hM⟩ ⟨M'.toClass, M', rfl, hM'⟩ ↔
      Relation.ReflTransGen IsEdgedStep (M, F) (M', F') := by
  constructor
  · have hstd : ∀ {A B : Marking X}, A.IsStandard → A.toClass = B.toClass → B.IsStandard :=
      fun hA e => by
        obtain ⟨g, -, rfl⟩ := exists_imageMarking_eq e
        exact BordismPresentation.isStandard_imageMarking g hA
    have key : ∀ {a b : StandardMarkingClass X}, (legoGraph X).Walk a b → ∀ (A B : Marking X),
        A.toClass = a.1 → B.toClass = b.1 → A.IsStandard → B.IsStandard →
        ∀ F G, IsEdgeChoice A F → IsEdgeChoice B G →
          Relation.ReflTransGen IsEdgedStep (A, F) (B, G) := by
      intro a b w
      induction w with
      | nil =>
        intro A B hA hB hAs hBs F G hF hG
        exact .single ⟨hAs, hBs, hF, hG, Or.inr (Or.inl (hA.trans hB.symm))⟩
      | cons hadj _ ih =>
        intro A B hA hB hAs hBs F G hF hG
        obtain ⟨-, ⟨N, N', h1, h2, h⟩ | ⟨N, N', h1, h2, h⟩⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hadj
        · have hN : N.IsStandard := hstd hAs (hA.trans h1.symm)
          have hN' : N'.IsStandard := by
            rename_i _ c _ _
            obtain ⟨L, hL, hLs⟩ := c.2
            exact hstd hLs (hL.trans h2.symm)
          obtain ⟨G₁, hG₁⟩ := exists_edgeChoice N
          obtain ⟨G₂, hG₂⟩ := exists_edgeChoice N'
          exact .head (b := (N, G₁)) ⟨hAs, hN, hF, hG₁, Or.inr (Or.inl (hA.trans h1.symm))⟩
            (.head (b := (N', G₂)) ⟨hN, hN', hG₁, hG₂, Or.inr (Or.inr (Or.inl h))⟩
              (ih N' B h2 hB hN' hBs G₂ G hG₂ hG))
        · have hN : N'.IsStandard := hstd hAs (hA.trans h2.symm)
          have hN' : N.IsStandard := by
            rename_i _ c _ _
            obtain ⟨L, hL, hLs⟩ := c.2
            exact hstd hLs (hL.trans h1.symm)
          obtain ⟨G₁, hG₁⟩ := exists_edgeChoice N'
          obtain ⟨G₂, hG₂⟩ := exists_edgeChoice N
          exact .head (b := (N', G₁)) ⟨hAs, hN, hF, hG₁, Or.inr (Or.inl (hA.trans h2.symm))⟩
            (.head (b := (N, G₂)) ⟨hN, hN', hG₁, hG₂, Or.inr (Or.inr (Or.inr h))⟩
              (ih N B h1 hB hN' hBs G₂ G hG₂ hG))
    rintro ⟨w⟩
    exact key w M M' rfl rfl hM hM' F F' hF hF'
  · have key : ∀ p q : Marking X × Set (Set S), IsEdgedStep p q →
        ∀ (hp : p.1.IsStandard) (hq : q.1.IsStandard),
          (legoGraph X).Reachable ⟨p.1.toClass, p.1, rfl, hp⟩ ⟨q.1.toClass, q.1, rfl, hq⟩ := by
      rintro ⟨A, FA⟩ ⟨B, FB⟩ ⟨-, -, -, -, h⟩ hp hq
      obtain ⟨rfl, -⟩ | e | h | h := h
      · rfl
      · exact (show (⟨A.toClass, A, rfl, hp⟩ : StandardMarkingClass X) =
          ⟨B.toClass, B, rfl, hq⟩ from Subtype.ext e) ▸ .rfl
      all_goals
        by_cases e : (⟨A.toClass, A, rfl, hp⟩ : StandardMarkingClass X) = ⟨B.toClass, B, rfl, hq⟩
        · exact e ▸ .rfl
      · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2
          ⟨e, Or.inl ⟨A, B, rfl, rfl, h⟩⟩)
      · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2
          ⟨e, Or.inr ⟨B, A, rfl, rfl, h⟩⟩)
    intro h
    have main : ∀ q, Relation.ReflTransGen IsEdgedStep (M, F) q → ∀ hq : q.1.IsStandard,
        (legoGraph X).Reachable ⟨M.toClass, M, rfl, hM⟩ ⟨q.1.toClass, q.1, rfl, hq⟩ := by
      intro q hq
      induction hq with
      | refl => exact fun _ => .rfl
      | tail _ hst ih => exact fun hc => (ih hst.1).trans (key _ _ hst hst.1 hc)
    exact main _ h hM'

end FurtherTheory.LegoGraph
