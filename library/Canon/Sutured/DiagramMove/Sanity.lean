import Canon.Lemmas.Sutured.DiagramPushforward
import Canon.Manifold3.HeegaardMove.Sanity
import Canon.Sutured.Diagram.Sanity
import Canon.Sutured.DiagramMove
import Canon.Sutured.DiagramMove.Witnesses.BallTurn
import Canon.Sutured.GeneratorSpinc.Sanity
import Canon.Sutured.Models.BallTilt
import Canon.Sutured.Models.HoledShell.Handleslide
import Canon.Sutured.Models.HoledShell.ParallelPush
import Canon.Sutured.Models.ShellMoves
import Canon.Sutured.Models.Stabilised.Diagram

/-!
# Tests for moves of balanced diagrams

The diagram of the ball is isotopic and diffeomorphic to itself; no diagram without circles is
obtained by a handleslide, and no diagram is a stabilisation of itself. Isotopic and diffeomorphic
diagrams have as many circles; a stabilisation has one pair more. A diagram with disjoint circles in
each family is isotopic to itself, isotopies and handleslides can be undone, no diagram is a
handleslide of itself, and so moves between admissible diagrams can be undone. The disc replacement
and the pair of circles that meet once are tested on subsets of the plane and the line. On the
shell, the crossed diagrams of slopes `1` and `-1` differ in both circles and are isotopic, one
admissible move apart and diffeomorphic; the parallel diagram is isotopic to them, but it is no
admissible move away and not diffeomorphic. Diffeomorphy of diagrams is an equivalence relation, and
the circles of diffeomorphic diagrams are freely homotopic. A handleslide keeps the circles of one
family; the new circles of a stabilisation meet each other once and no other circle. The diagram of
the ball with one pair of circles that meet once is a stabilisation of the one without circles, one
admissible move away in either direction. Tilting the middle of the ball gives a second diagram
without circles, diffeomorphic to the first but on another surface, so not isotopic to it and no
move away. A stabilisation keeps the surface near the boundary of the manifold; with all spheres in
the ball turned, the diagram with one pair of circles is no stabilisation of the one without
circles. On the shell without a ball, sliding a lower circle over the one around the hole is a
handleslide and an admissible move, and no isotopy, while pushing it off itself to a parallel circle
is an isotopy and no handleslide.
-/

namespace Sutured.Test

open scoped Manifold ContDiff
open Set

noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- Example: the diagram of the ball is isotopic to itself. -/
theorem isIsotopy_ballDiagram : BalancedDiagram.IsIsotopy ballDiagram ballDiagram := by
  refine ⟨rfl, rfl, ?_, ?_⟩ <;>
  exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun _ => ⟨fun i => i.elim0, fun i => i.elim0⟩⟩

/-- Example: it is a move between admissible diagrams. -/
theorem isAdmissibleMove_ballDiagram :
    BalancedDiagram.IsAdmissibleMove ballDiagram ballDiagram :=
  ⟨isAdmissible_ballDiagram, isAdmissible_ballDiagram, Or.inl isIsotopy_ballDiagram⟩

/-- Every diagram is diffeomorphic to itself. -/
theorem areDiffeomorphic_refl (D : BalancedDiagram γ) : BalancedDiagram.AreDiffeomorphic D D :=
  ⟨fun _ => Diffeomorph.refl (𝓡∂ 3) M ∞, contMDiff_snd, fun _ => rfl,
    fun _ => ⟨image_id _, image_id _, fun _ => image_id _⟩, image_id _, rfl, Equiv.refl _,
    Equiv.refl _, fun _ => ⟨image_id _, image_id _⟩⟩

/-- Diffeomorphy of diagrams is symmetric: the isotopy is run backwards from its end. -/
theorem areDiffeomorphic_symm {D D' : BalancedDiagram γ}
    (h : BalancedDiagram.AreDiffeomorphic D D') : BalancedDiagram.AreDiffeomorphic D' D := by
  obtain ⟨H, hsm, h0, hγ, hS, hn, σ, τ, hc⟩ := h
  have hback : ∀ t (s : Set M), H t '' s = s → (H t).symm '' s = s := fun t s hs => by
    conv_lhs => rw [← hs, image_image]
    simp
  have h1 : ∀ s : Set M, ((H 1).symm.trans (H (1 - 1))) '' s = (H 1).symm '' s := fun s =>
    image_congr fun q _ => by simp [h0]
  refine ⟨fun t => (H 1).symm.trans (H (1 - t)), ?_, fun q => by simp,
    fun t => ⟨?_, ?_, fun i => ?_⟩, ?_, hn.symm,
    (finCongr hn).trans (σ.symm.trans (finCongr hn.symm)),
    (finCongr hn).trans (τ.symm.trans (finCongr hn.symm)), fun i => ⟨?_, ?_⟩⟩
  · exact hsm.comp (((contDiff_const.sub contDiff_id).comp_contMDiff contMDiff_fst).prodMk
      ((H 1).symm.contMDiff.comp contMDiff_snd))
  · rw [Diffeomorph.coe_trans, image_comp, hback _ _ (hγ 1).1, (hγ (1 - t)).1]
  · rw [Diffeomorph.coe_trans, image_comp, hback _ _ (hγ 1).2.1, (hγ (1 - t)).2.1]
  · rw [Diffeomorph.coe_trans, image_comp, hback _ _ ((hγ 1).2.2 i), (hγ (1 - t)).2.2 i]
  · rw [h1, ← hS, image_image]
    simp
  · have e := (hc (σ.symm (Fin.cast hn i))).1
    simp only [Equiv.apply_symm_apply] at e
    rw [h1, show range (D'.lowerInM i) = H 1 '' range (D.lowerInM (σ.symm (Fin.cast hn i))) by
      rw [e]; simp, image_image]
    simp
  · have e := (hc (τ.symm (Fin.cast hn i))).2
    simp only [Equiv.apply_symm_apply] at e
    rw [h1, show range (D'.upperInM i) = H 1 '' range (D.upperInM (τ.symm (Fin.cast hn i))) by
      rw [e]; simp, image_image]
    simp

/-- Diffeomorphy of diagrams is transitive. -/
theorem areDiffeomorphic_trans {D D' D'' : BalancedDiagram γ}
    (h : BalancedDiagram.AreDiffeomorphic D D') (h' : BalancedDiagram.AreDiffeomorphic D' D'') :
    BalancedDiagram.AreDiffeomorphic D D'' := by
  obtain ⟨H, hsm, h0, hγ, hS, hn, σ, τ, hc⟩ := h
  obtain ⟨K, ksm, k0, kγ, kS, kn, σ', τ', kc⟩ := h'
  refine ⟨fun t => (H t).trans (K t), ?_, fun q => by simp [h0, k0],
    fun t => ⟨?_, ?_, fun i => ?_⟩, ?_, kn.trans hn,
    σ.trans ((finCongr hn.symm).trans (σ'.trans (finCongr hn))),
    τ.trans ((finCongr hn.symm).trans (τ'.trans (finCongr hn))), fun i => ⟨?_, ?_⟩⟩
  · exact ksm.comp (contMDiff_fst.prodMk hsm)
  · rw [Diffeomorph.coe_trans, image_comp, (hγ t).1, (kγ t).1]
  · rw [Diffeomorph.coe_trans, image_comp, (hγ t).2.1, (kγ t).2.1]
  · rw [Diffeomorph.coe_trans, image_comp, (hγ t).2.2 i, (kγ t).2.2 i]
  · rw [Diffeomorph.coe_trans, image_comp, hS, kS]
  · rw [Diffeomorph.coe_trans, image_comp, (hc i).1, (kc _).1]
    simp
  · rw [Diffeomorph.coe_trans, image_comp, (hc i).2, (kc _).2]
    simp

/-- The circles of diffeomorphic diagrams are freely homotopic in the manifold, each to a
parametrisation of the one that it is carried to. -/
theorem exists_homotopy_of_areDiffeomorphic {D D' : BalancedDiagram γ}
    (h : BalancedDiagram.AreDiffeomorphic D D') :
    ∃ σ τ : Fin D.size ≃ Fin D'.size, ∀ i,
      (∃ F : ℝ × Circle → M, Continuous F ∧ (∀ u, F (0, u) = D.lowerInM i u) ∧
        (Function.Injective fun u => F (1, u)) ∧
        range (fun u => F (1, u)) = range (D'.lowerInM (σ i))) ∧
      ∃ F : ℝ × Circle → M, Continuous F ∧ (∀ u, F (0, u) = D.upperInM i u) ∧
        (Function.Injective fun u => F (1, u)) ∧
        range (fun u => F (1, u)) = range (D'.upperInM (τ i)) := by
  obtain ⟨H, hsm, h0, -, -, hn, σ, τ, hc⟩ := h
  have key {c c' : Circle → M} (hc : Topology.IsEmbedding c) (h1 : H 1 '' range c = range c') :
      ∃ F : ℝ × Circle → M, Continuous F ∧ (∀ u, F (0, u) = c u) ∧
        (Function.Injective fun u => F (1, u)) ∧ range (fun u => F (1, u)) = range c' :=
    ⟨fun a => H a.1 (c a.2), hsm.continuous.comp (continuous_fst.prodMk (hc.continuous.comp
      continuous_snd)), fun u => h0 _, (H 1).injective.comp hc.injective,
      (range_comp (H 1) c).trans h1⟩
  exact ⟨σ.trans (finCongr hn.symm), τ.trans (finCongr hn.symm), fun i =>
    ⟨key (D.isEmbedding.comp (D.lower_isSmoothEmbedding i).isEmbedding) (hc i).1,
      key (D.isEmbedding.comp (D.upper_isSmoothEmbedding i).isEmbedding) (hc i).2⟩⟩

/-- A handleslide keeps every circle of one of the families. -/
theorem range_eq_of_isHandleslide {D D' : BalancedDiagram γ}
    (h : BalancedDiagram.IsHandleslide D D') : ∃ e : Fin D.size ≃ Fin D'.size,
      (∀ i, range (D'.upperInM (e i)) = range (D.upperInM i)) ∨
        ∀ i, range (D'.lowerInM (e i)) = range (D.lowerInM i) := by
  obtain ⟨hn, -, ⟨-, h⟩ | ⟨-, h⟩⟩ := h
  exacts [⟨finCongr hn.symm, Or.inl h⟩, ⟨finCongr hn.symm, Or.inr h⟩]

/-- The new circles of a stabilisation meet each other in one point and none of the others. -/
theorem exists_new_circles_of_isStabilisation {D D' : BalancedDiagram γ}
    (h : BalancedDiagram.IsStabilisation D D') : ∃ j k,
      (∃ p, range (D'.lowerInM j) ∩ range (D'.upperInM k) = {p}) ∧
        (∀ i ≠ k, Disjoint (range (D'.lowerInM j)) (range (D'.upperInM i))) ∧
        ∀ i ≠ j, Disjoint (range (D'.lowerInM i)) (range (D'.upperInM k)) := by
  obtain ⟨hn, B, -, -, a, e, ho, hl, hu, hp⟩ := h
  have key (f : Fin (D.size + 1) ≃ Fin (D.size + 1)) {i : Fin D'.size}
      (hi : i ≠ Fin.cast hn.symm (f (Fin.last _))) :
      ∃ l : Fin D.size, i = Fin.cast hn.symm (f l.castSucc) := by
    obtain ⟨l, hl⟩ := f.surjective (Fin.cast hn i)
    refine (Fin.eq_castSucc_or_eq_last l).elim (fun ⟨m, hm⟩ => ⟨m, ?_⟩) fun hm => absurd ?_ hi <;>
      simp [← hm, hl]
  refine ⟨_, _, hp, fun i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨l, rfl⟩ := key e hi
    rw [(ho l).2.2.2]
    exact ((ho l).2.1.mono_right (hl.trans interior_subset)).symm
  · obtain ⟨l, rfl⟩ := key a hi
    rw [(ho l).2.2.1]
    exact (ho l).1.mono_right (hu.trans interior_subset)

/-- A handleslide needs two circles in a family. -/
theorem two_le_size_of_isHandleslide {D D' : BalancedDiagram γ}
    (h : BalancedDiagram.IsHandleslide D D') : 2 ≤ D.size := by
  obtain ⟨-, -, ⟨⟨i, j, hij, -⟩, -⟩ | ⟨⟨i, j, hij, -⟩, -⟩⟩ := h <;>
  · by_contra hlt
    exact hij (Fin.ext (by omega))

/-- Non-example: no handleslide without circles. -/
theorem not_isHandleslide_ballDiagram (D' : BalancedDiagram ballSutured) :
    ¬ BalancedDiagram.IsHandleslide ballDiagram D' := fun h => by
  simpa [ballDiagram] using two_le_size_of_isHandleslide h

/-- Non-example: a diagram is no stabilisation of itself. -/
theorem not_isStabilisation_self (D : BalancedDiagram γ) :
    ¬ BalancedDiagram.IsStabilisation D D := fun ⟨h, _⟩ => Nat.ne_of_lt (Nat.lt_succ_self _) h

/-- Isotopic and diffeomorphic diagrams have as many circles, a stabilisation one pair more. -/
theorem size_eq_of_moves {D D' : BalancedDiagram γ} :
    (BalancedDiagram.IsIsotopy D D' → D'.size = D.size) ∧
      (BalancedDiagram.AreDiffeomorphic D D' → D'.size = D.size) ∧
      (BalancedDiagram.IsStabilisation D D' → D'.size = D.size + 1) :=
  ⟨fun ⟨h, _⟩ => h, fun ⟨_, _, _, _, _, h, _⟩ => h, fun ⟨h, _⟩ => h⟩

omit [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [T2Space M] in
/-- An isotopy of a family of circles is one of the renumbered family. -/
theorem isCircleIsotopy_reindex {S b : Set M} {m n : ℕ} (e : Fin m ≃ Fin n)
    {c c' : Fin n → Circle → M} (h : Manifold3.IsCircleIsotopy S b c c') :
    Manifold3.IsCircleIsotopy S b (fun i => c (e i)) (fun i => c' (e i)) := by
  obtain ⟨F, hF, h0, h1, ht⟩ := h
  exact ⟨fun i => F (e i), fun i => hF _, fun i => h0 _, fun i => h1 _,
    fun t => ⟨fun i => (ht t).1 _, fun i j hij => (ht t).2 (e.injective.ne hij)⟩⟩

omit [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [T2Space M] in
/-- A handleslide of a family of circles is one of the renumbered family. -/
theorem isCircleHandleslide_reindex {S b : Set M} {m n : ℕ} (e : Fin m ≃ Fin n)
    {c c' : Fin n → Circle → M} (h : Manifold3.IsCircleHandleslide S b c c') :
    Manifold3.IsCircleHandleslide S b (fun i => c (e i)) (fun i => c' (e i)) := by
  obtain ⟨i, j, hij, h1, P, hP, hr, hd, he⟩ := h
  refine ⟨e.symm i, e.symm j, e.symm.injective.ne hij, fun l hl => h1 _ ?_, P, hP, hr,
    fun l hli hlj => hd _ ?_ ?_, by simpa using he⟩ <;>
  · intro h'
    first
      | exact hl (by simp [← h'])
      | exact hli (by simp [← h'])
      | exact hlj (by simp [← h'])

/-- A diagram whose circles of each kind are disjoint is isotopic to itself. -/
theorem isIsotopy_refl (D : BalancedDiagram γ)
    (hl : Pairwise fun i j => Disjoint (range (D.lowerInM i)) (range (D.lowerInM j)))
    (hu : Pairwise fun i j => Disjoint (range (D.upperInM i)) (range (D.upperInM j))) :
    BalancedDiagram.IsIsotopy D D :=
  ⟨rfl, rfl,
    Manifold3.isCircleIsotopy_refl
      (fun i => D.isEmbedding.comp (D.lower_isSmoothEmbedding i).isEmbedding)
      (fun i => by simpa [BalancedDiagram.lowerInM] using range_comp_subset_range _ _) hl,
    Manifold3.isCircleIsotopy_refl
      (fun i => D.isEmbedding.comp (D.upper_isSmoothEmbedding i).isEmbedding)
      (fun i => by simpa [BalancedDiagram.upperInM] using range_comp_subset_range _ _) hu⟩

/-- Every diagram is isotopic to itself: its circles of each kind are disjoint. -/
theorem isIsotopy_self (D : BalancedDiagram γ) : BalancedDiagram.IsIsotopy D D :=
  isIsotopy_refl D
    (fun i j h => by
      simpa [BalancedDiagram.lowerInM, range_comp, disjoint_image_iff D.isEmbedding.injective]
        using D.lower_pairwise_disjoint h)
    (fun i j h => by
      simpa [BalancedDiagram.upperInM, range_comp, disjoint_image_iff D.isEmbedding.injective]
        using D.upper_pairwise_disjoint h)

/-- An isotopy of diagrams can be run backwards. -/
theorem isIsotopy_symm {D D' : BalancedDiagram γ} (h : BalancedDiagram.IsIsotopy D D') :
    BalancedDiagram.IsIsotopy D' D := by
  obtain ⟨hn, hr, hl, hu⟩ := h
  refine ⟨hn.symm, hr.symm, ?_, ?_⟩ <;> rw [hr]
  · simpa using isCircleIsotopy_reindex (finCongr hn) hl.symm
  · simpa using isCircleIsotopy_reindex (finCongr hn) hu.symm

/-- A handleslide can be undone. -/
theorem isHandleslide_symm {D D' : BalancedDiagram γ} (h : BalancedDiagram.IsHandleslide D D') :
    BalancedDiagram.IsHandleslide D' D := by
  obtain ⟨hn, hr, ⟨hs, he⟩ | ⟨hs, he⟩⟩ := h <;> refine ⟨hn.symm, hr.symm, ?_⟩ <;> rw [hr]
  · exact Or.inl ⟨by simpa using isCircleHandleslide_reindex (finCongr hn) hs.symm,
      fun i => by simpa using (he (Fin.cast hn i)).symm⟩
  · exact Or.inr ⟨by simpa using isCircleHandleslide_reindex (finCongr hn) hs.symm,
      fun i => by simpa using (he (Fin.cast hn i)).symm⟩

/-- Non-example: a handleslide changes a circle, so no diagram is a handleslide of itself. -/
theorem not_isHandleslide_self (D : BalancedDiagram γ) :
    ¬ BalancedDiagram.IsHandleslide D D := by
  rintro ⟨h, -, ⟨hs, -⟩ | ⟨hs, -⟩⟩ <;>
  · obtain ⟨-, j, -, -, hd, -⟩ := hs.exists_disjoint
    exact Set.disjoint_left.1 hd (mem_range_self 1) (by simp)

/-- A move between admissible diagrams has admissible ends and can be undone. -/
theorem isAdmissibleMove_symm {D D' : BalancedDiagram γ}
    (h : BalancedDiagram.IsAdmissibleMove D D') :
    BalancedDiagram.IsAdmissibleMove D' D ∧ D.IsAdmissible := by
  obtain ⟨ha, hb, hc | hc | hc | hc⟩ := h
  · exact ⟨⟨hb, ha, Or.inl (isIsotopy_symm hc)⟩, ha⟩
  · exact ⟨⟨hb, ha, Or.inr (Or.inl (isHandleslide_symm hc))⟩, ha⟩
  · exact ⟨⟨hb, ha, Or.inr (Or.inr (Or.inr hc))⟩, ha⟩
  · exact ⟨⟨hb, ha, Or.inr (Or.inr (Or.inl hc))⟩, ha⟩

/-- Example: some sutured manifold with nonempty `R₊` has a diagram, reaching the boundary, that is
isotopic and diffeomorphic to itself and is an admissible move from itself, but is no handleslide
and no stabilisation of itself. -/
theorem exists_moves_self :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (δ : SuturedManifold o) (D : BalancedDiagram δ),
      δ.rPlus.Nonempty ∧ (closure (range D.inclusion) ∩ (𝓡∂ 3).boundary X).Nonempty ∧
        BalancedDiagram.IsIsotopy D D ∧ BalancedDiagram.AreDiffeomorphic D D ∧
        BalancedDiagram.IsAdmissibleMove D D ∧
        ¬ BalancedDiagram.IsHandleslide D D ∧ ¬ BalancedDiagram.IsStabilisation D D :=
  ⟨Manifold.ClosedBall 3, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, Manifold.ClosedBall.orientation 3, ballSutured, ballDiagram,
    ⟨band (1, 2), (band_mem_cap_one (1, 2)).2 (by norm_num)⟩,
    closure_equatorDisc_meets_boundary, isIsotopy_ballDiagram, areDiffeomorphic_refl _,
    isAdmissibleMove_ballDiagram,
    not_isHandleslide_self _, not_isStabilisation_self _⟩

/-- Example: a disc in the plane is replaced by itself, and changing the surface on the edge of
the ball is no replacement. -/
theorem isDiscReplacement_plane :
    BalancedDiagram.IsDiscReplacement (Metric.closedBall (0 : ℂ) 1) (Metric.closedBall (0 : ℂ) 1)
        (Metric.closedBall 0 1) ∧
      ¬ BalancedDiagram.IsDiscReplacement (Metric.closedBall (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)
        (Metric.closedBall 0 1) := by
  refine ⟨⟨⟨Homeomorph.setCongr (inter_self _)⟩, rfl⟩, fun h => ?_⟩
  have h1 := (Set.ext_iff.1 h.2 1).2
  rw [interior_closedBall _ one_ne_zero] at h1
  simp at h1

/-- Example and non-example: two sets that meet once, and two that do not meet. -/
theorem meetOnceInside_real :
    BalancedDiagram.MeetOnceInside (univ : Set ℝ) (Icc 0 1) (Icc 1 2) ∧
      ¬ BalancedDiagram.MeetOnceInside (univ : Set ℝ) (Icc 0 1) (Icc 2 3) ∧
      ¬ BalancedDiagram.MeetOnceInside (univ : Set ℝ) (Icc 0 2) (Icc 1 3) := by
  refine ⟨⟨by simp, by simp, 1, by rw [Icc_inter_Icc]; norm_num⟩, fun ⟨_, _, p, hp⟩ => ?_,
    fun ⟨_, _, p, hp⟩ => ?_⟩
  · have := (Set.ext_iff.1 hp p).2 rfl
    simp only [mem_inter_iff, mem_Icc] at this
    linarith
  · have h1 := (Set.ext_iff.1 hp 1).1 (by norm_num)
    have h2 := (Set.ext_iff.1 hp 2).1 (by norm_num)
    simp only [mem_singleton_iff] at h1 h2
    linarith

/-- Example and non-example on the shell: the crossed diagrams of slopes `1` and `-1` differ in
both circles, are isotopic and diffeomorphic and one admissible move apart; the parallel diagram
is isotopic to the first, but no admissible move away and not diffeomorphic to it. -/
theorem exists_moves_shell :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (δ : SuturedManifold o) (D D' E : BalancedDiagram δ),
      0 < D.size ∧ D.IsAdmissible ∧ ¬ E.IsAdmissible ∧
        (∀ i j, range (D.lowerInM i) ≠ range (D'.lowerInM j)) ∧
        (∀ i j, range (D.upperInM i) ≠ range (D'.upperInM j)) ∧
        BalancedDiagram.IsIsotopy D D' ∧ BalancedDiagram.IsIsotopy D E ∧
        BalancedDiagram.IsAdmissibleMove D D' ∧ ¬ BalancedDiagram.IsAdmissibleMove D E ∧
        BalancedDiagram.AreDiffeomorphic D D' ∧ ¬ BalancedDiagram.AreDiffeomorphic D E := by
  have h : |(1 : ℝ)| ≠ |(0 : ℝ)| := by norm_num
  have h' : |(-1 : ℝ)| ≠ |(0 : ℝ)| := by norm_num
  have hp : |(0 : ℝ)| ≠ |(1 : ℝ)| := by norm_num
  refine ⟨Shell, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    _, Shell.sutures, Shell.diagram 1 0 h, Shell.diagram (-1) 0 h', Shell.diagram 0 1 hp,
    Nat.one_pos, Shell.isAdmissible_crossed, Shell.not_isAdmissible_parallel one_pos,
    fun i j => ?_, fun i j => ?_, Shell.isIsotopy_diagram h h', Shell.isIsotopy_diagram h hp,
    Shell.isAdmissibleMove_crossed h h', Shell.not_isAdmissibleMove_parallel _ one_pos,
    Shell.areDiffeomorphic_half_turn h h', Shell.not_areDiffeomorphic_parallel h hp⟩
  · rw [show i = (0 : Fin 1) from Subsingleton.elim (α := Fin 1) _ _,
      show j = (0 : Fin 1) from Subsingleton.elim (α := Fin 1) _ _]
    exact Shell.range_lowerInM_ne h h'
  · rw [show i = (0 : Fin 1) from Subsingleton.elim (α := Fin 1) _ _,
      show j = (0 : Fin 1) from Subsingleton.elim (α := Fin 1) _ _]
    intro he
    change range (Shell.equator ∘ Shell.equatorCircle (-1) (-0)) =
      range (Shell.equator ∘ Shell.equatorCircle (- -1) (-0)) at he
    simp only [neg_zero, neg_neg] at he
    exact Shell.range_lowerInM_ne h h' he.symm

/-- Example: the ball has a diagram with one pair of circles meeting once that is a stabilisation
of its diagram without circles. -/
theorem isStabilisation_ballDiagram :
    BalancedDiagram.IsStabilisation ballDiagram Stabilised.diagram := by
  obtain ⟨hl, hu⟩ := Stabilised.circles_subset_interior
  obtain ⟨p, hp⟩ := Stabilised.exists_inter_eq_singleton
  refine ⟨rfl, Stabilised.innerBall, Stabilised.isInteriorBall_innerBall,
    ⟨Stabilised.nonempty_homeomorph_inter, Stabilised.range_inclusion_diff⟩, Equiv.refl _,
    Equiv.refl _, fun i => i.elim0, ?_, ?_, p, ?_⟩
  · exact (Stabilised.range_circles_inBall _).1.trans_subset hl
  · exact (Stabilised.range_circles_inBall _).2.trans_subset hu
  · exact (congrArg₂ (· ∩ ·) (Stabilised.range_circles_inBall _).1
      (Stabilised.range_circles_inBall _).2).trans hp

/-- Example: a stabilisation changes the surface, its new lower circle meets its new upper one,
and with admissible ends it is a move in either direction, but no isotopy. -/
theorem exists_stabilisation :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (δ : SuturedManifold o) (D D' : BalancedDiagram δ),
      D.size = 0 ∧ D'.size = 1 ∧ range D'.inclusion ≠ range D.inclusion ∧
        (∀ i j, (range (D'.lowerInM i) ∩ range (D'.upperInM j)).Nonempty) ∧
        BalancedDiagram.IsStabilisation D D' ∧ ¬ BalancedDiagram.IsStabilisation D' D ∧
        BalancedDiagram.IsAdmissibleMove D D' ∧ BalancedDiagram.IsAdmissibleMove D' D ∧
        ¬ BalancedDiagram.IsIsotopy D D' := by
  refine ⟨Manifold.ClosedBall 3, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, Manifold.ClosedBall.orientation 3, ballSutured, ballDiagram, Stabilised.diagram,
    rfl, rfl, fun h => ?_, fun i j => ?_, isStabilisation_ballDiagram, fun ⟨h, _⟩ => ?_,
    ⟨isAdmissible_ballDiagram, Stabilised.isAdmissible_diagram,
      Or.inr (Or.inr (Or.inl isStabilisation_ballDiagram))⟩,
    ⟨Stabilised.isAdmissible_diagram, isAdmissible_ballDiagram,
      Or.inr (Or.inr (Or.inr isStabilisation_ballDiagram))⟩, fun ⟨h, _⟩ => ?_⟩
  · have hq : Stabilised.inclusion (Stabilised.lowerCircle 1) ∈ range equatorDisc :=
      h ▸ mem_range_self _
    rw [range_equatorDisc] at hq
    have h2 : Stabilised.ovalPoint ((1 : Circle) : ℂ) 2 = 0 := hq.2
    simp [Stabilised.ovalPoint, Stabilised.ovalHeight, Stabilised.scale_pos.ne'] at h2
  · obtain ⟨p, hp⟩ := Stabilised.exists_inter_eq_singleton
    refine ⟨p, ?_⟩
    show p ∈ range (Stabilised.diagram.inclusion ∘ Stabilised.diagram.lower i) ∩
      range (Stabilised.diagram.inclusion ∘ Stabilised.diagram.upper j)
    rw [(Stabilised.range_circles_inBall i).1, (Stabilised.range_circles_inBall j).2, hp]
    rfl
  · exact absurd (show (0 : ℕ) = 1 + 1 from h) (by decide)
  · exact absurd (show (1 : ℕ) = 0 from h) (by decide)

/-- A stabilisation keeps the surface near the boundary: the two surfaces agree outside a compact
set of interior points. -/
theorem exists_isCompact_of_isStabilisation {D D' : BalancedDiagram γ}
    (h : BalancedDiagram.IsStabilisation D D') :
    ∃ K : Set M, IsCompact K ∧ K ⊆ (𝓡∂ 3).interior M ∧
      range D'.inclusion \ K = range D.inclusion \ K := by
  obtain ⟨-, B, hB, ⟨-, hr⟩, -⟩ := h
  refine ⟨B, hB.isClosed.isCompact, fun q hq => isInteriorPoint_of_mem_isInteriorBall hB hq, ?_⟩
  have hsub : ∀ s : Set M, s \ B = (s \ interior B) \ B := fun s => by
    rw [sdiff_sdiff, union_eq_self_of_subset_left interior_subset]
  rw [hsub, hr, ← hsub]

/-- Non-example: every sphere about the centre of the ball is turned, by an angle that tends to zero
at the boundary. The diagram without circles becomes a diffeomorphic one that still meets a ball
about the new pair of circles in a disc, but the diagram with this pair is no stabilisation of it:
the surfaces differ near the boundary. -/
theorem exists_not_isStabilisation :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (δ : SuturedManifold o) (D₀ D D' : BalancedDiagram δ)
      (B : Set X), D.size = 0 ∧ D'.size = 1 ∧ BalancedDiagram.IsInteriorBall B ∧
        Nonempty (↥(range D.inclusion ∩ B) ≃ₜ Metric.closedBall (0 : ℂ) 1) ∧
        (∀ i j, BalancedDiagram.MeetOnceInside B (range (D'.lowerInM i)) (range (D'.upperInM j))) ∧
        BalancedDiagram.AreDiffeomorphic D₀ D ∧ BalancedDiagram.IsStabilisation D₀ D' ∧
        ¬ BalancedDiagram.IsStabilisation D D' := by
  refine ⟨Manifold.ClosedBall 3, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, Manifold.ClosedBall.orientation 3, ballSutured, ballDiagram,
    BallTurn.turnedDiagram, Stabilised.diagram, Stabilised.innerBall, rfl, rfl,
    Stabilised.isInteriorBall_innerBall, BallTurn.nonempty_homeomorph_inter, fun i j => ?_,
    BallTurn.areDiffeomorphic_turnedDiagram, isStabilisation_ballDiagram, fun h => ?_⟩
  · obtain ⟨hl, hu⟩ := Stabilised.circles_subset_interior
    obtain ⟨p, hp⟩ := Stabilised.exists_inter_eq_singleton
    exact ⟨(Stabilised.range_circles_inBall i).1.trans_subset hl,
      (Stabilised.range_circles_inBall j).2.trans_subset hu, p,
      (congrArg₂ (· ∩ ·) (Stabilised.range_circles_inBall i).1
        (Stabilised.range_circles_inBall j).2).trans hp⟩
  · obtain ⟨K, hK, hKi, hr⟩ := exists_isCompact_of_isStabilisation h
    obtain ⟨R, hR, hKR⟩ : ∃ R : ℝ, R < 1 ∧ ∀ q ∈ K, q.val ∈ Metric.closedBall 0 R := by
      rcases K.eq_empty_or_nonempty with rfl | hne
      · exact ⟨0, one_pos, fun q hq => hq.elim⟩
      · obtain ⟨b, hb, hmax⟩ := hK.exists_isMaxOn hne
          (continuous_norm.comp Manifold.ClosedBall.continuous_val).continuousOn
        have hbi : b ∈ (𝓡∂ 3).interior (Manifold.ClosedBall 3) := hKi hb
        rw [Manifold.ClosedBall.interior_eq] at hbi
        exact ⟨‖b.val‖, hbi, fun q hq => mem_closedBall_zero_iff.2 (hmax hq)⟩
    obtain ⟨q, hq, hn, hnot⟩ := BallTurn.exists_notMem_range
      (r := (max R (2 / 5) + 1) / 2) (by positivity) (by
        have := max_lt hR (show (2 / 5 : ℝ) < 1 by norm_num)
        linarith)
    have hmax := max_lt hR (show (2 / 5 : ℝ) < 1 by norm_num)
    have hqK : q ∉ K := fun hqK => by
      have := mem_closedBall_zero_iff.1 (hKR q hqK)
      linarith [le_max_left R (2 / 5)]
    have hqB : q ∉ interior Stabilised.innerBall := fun hqB => by
      have hq5 : q ∈ Stabilised.innerBall := interior_subset hqB
      have : ‖q.val‖ ≤ 2 / 5 := hq5
      linarith [le_max_right R (2 / 5)]
    have hqS : q ∈ range Stabilised.diagram.inclusion :=
      (Stabilised.range_inclusion_diff.ge ⟨hq, hqB⟩).1
    exact hnot (hr.le ⟨hqS, hqK⟩).1

/-- Non-example: with the middle of the ball tilted, the diagram without circles becomes a
diffeomorphic one with as many circles on another surface, which no isotopy and no move reaches. -/
theorem exists_diffeomorphic_not_isIsotopy :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (δ : SuturedManifold o) (D D' : BalancedDiagram δ),
      D.size = 0 ∧ D'.size = 0 ∧ range D'.inclusion ≠ range D.inclusion ∧
        D.IsAdmissible ∧ D'.IsAdmissible ∧ BalancedDiagram.AreDiffeomorphic D D' ∧
        ¬ BalancedDiagram.IsIsotopy D D' ∧ ¬ BalancedDiagram.IsAdmissibleMove D D' := by
  obtain ⟨D', hD, hr, -, ha⟩ := BalancedDiagram.exists_areDiffeomorphic_of_isotopy ballDiagram
    BallTilt.tilt BallTilt.contMDiff_tilt_joint BallTilt.tilt_zero
    fun τ q hq => (BallTilt.tilt_boundary τ hq).1
  have hsize : D'.size = 0 := by
    obtain ⟨-, -, -, -, -, h, -⟩ := hD
    exact h
  have hne : range D'.inclusion ≠ range ballDiagram.inclusion := fun he => by
    have hp : BallTilt.probe ∈ range equatorDisc := by
      rw [range_equatorDisc]
      exact BallTilt.probe_spec
    have hq : BallTilt.tilt 1 BallTilt.probe ∈ range equatorDisc :=
      (hr.symm.trans he) ▸ mem_image_of_mem (BallTilt.tilt 1) hp
    rw [range_equatorDisc] at hq
    have h2 := hq.2
    rw [BallTilt.tilt_one_val_two] at h2
    norm_num at h2
  refine ⟨Manifold.ClosedBall 3, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, Manifold.ClosedBall.orientation 3, ballSutured, ballDiagram, D', rfl, hsize,
    hne, isAdmissible_ballDiagram, ha isAdmissible_ballDiagram, hD, fun ⟨_, h, _⟩ => hne h, ?_⟩
  rintro ⟨-, -, hm⟩
  rcases hm with ⟨_, h, _⟩ | h | ⟨h, _⟩ | ⟨h, _⟩
  · exact hne h
  · exact not_isHandleslide_ballDiagram D' h
  · exact absurd (hsize.symm.trans h) (by decide)
  · exact absurd (show (0 : ℕ) = D'.size + 1 from h) (Nat.succ_ne_zero _).symm

/-- Example: on the shell without a ball a lower circle is slid over the one around the hole, the
upper circles, which cross both, staying: a handleslide and an admissible move in either
direction, but no isotopy, as one of the circles winds around the hole and the other does not. -/
theorem exists_handleslide :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (δ : SuturedManifold o) (D D' : BalancedDiagram δ)
      (h : D'.size = D.size), D.size = 2 ∧ range D'.inclusion = range D.inclusion ∧
        (∃ i, range (D'.lowerInM (Fin.cast h.symm i)) ≠ range (D.lowerInM i)) ∧
        (∀ i, range (D'.upperInM (Fin.cast h.symm i)) = range (D.upperInM i)) ∧
        (∀ i, (range (D.lowerInM i) ∩ range (D.upperInM i)).Nonempty) ∧
        BalancedDiagram.IsHandleslide D D' ∧ BalancedDiagram.IsHandleslide D' D ∧
        ¬ BalancedDiagram.IsIsotopy D D' ∧
        BalancedDiagram.IsAdmissibleMove D D' ∧ BalancedDiagram.IsAdmissibleMove D' D :=
  ⟨HoledShell, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    HoledShell.sutures, HoledShell.smallDiagram, HoledShell.bigDiagram, rfl, rfl, rfl,
    ⟨(0 : Fin 2), HoledShell.range_lowerInM_zero_ne.symm⟩, fun _ => rfl,
    HoledShell.nonempty_inter_circles _,
    HoledShell.isHandleslide_diagram, isHandleslide_symm HoledShell.isHandleslide_diagram,
    HoledShell.not_isIsotopy_diagram, HoledShell.isAdmissibleMove_diagram,
    (isAdmissibleMove_symm HoledShell.isAdmissibleMove_diagram).1⟩

/-- Example: on the shell without a ball a lower circle is pushed to a disjoint parallel one: an
isotopy, but no handleslide, as the three circles bound no pair of pants. -/
theorem exists_isotopy_not_isHandleslide :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (δ : SuturedManifold o) (D D' : BalancedDiagram δ)
      (h : D'.size = D.size), D.size = 2 ∧ range D'.inclusion = range D.inclusion ∧
        (∀ i, range (D'.upperInM (Fin.cast h.symm i)) = range (D.upperInM i)) ∧
        (∃ j, (∀ l, l ≠ j → range (D'.lowerInM (Fin.cast h.symm l)) = range (D.lowerInM l)) ∧
          Disjoint (range (D.lowerInM j)) (range (D'.lowerInM (Fin.cast h.symm j)))) ∧
        BalancedDiagram.IsIsotopy D D' ∧ ¬ BalancedDiagram.IsHandleslide D D' :=
  ⟨HoledShell, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    HoledShell.sutures, HoledShell.smallDiagram, HoledShell.pushedDiagram, rfl, rfl, rfl,
    fun _ => rfl, ⟨(0 : Fin 2), HoledShell.range_lowerInM_pushed,
      HoledShell.disjoint_lowerInM_pushed⟩,
    HoledShell.isIsotopy_pushed, HoledShell.not_isHandleslide_pushed⟩

end

end Sutured.Test
