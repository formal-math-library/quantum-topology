import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.ArcPreimage
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.CornerPaths
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Lift.StepStates
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Uniqueness.TriangleEdges
import Canon.Other.Proofs.Lemmas.Skein.StatedIsotopy.Separated
import Canon.Other.Proofs.Skein.QuantumTrace.Axioms

/-!
# A falling arc near a marked point, cut into ideal triangles

Let a tangle be one arc without double points in the surface, upright and of falling height, cut
into arcs in the corners of ideal triangles. These arcs lie one above the other. If the arc starts
in a last half of a side with `+`, ends in a first half with `-` and passes from last halves to
first halves at the cuts, every compatible state has a corner arc with signs of value zero or an
arc back to its side with equal signs.

## Main results

* `Canon.SurfaceGluing.IsPreimage.exists_stack`
* `Canon.SurfaceGluing.IsPreimage.exists_zero_arc`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.SurfaceGluing.IsPreimage

open Skein

variable {S : MarkedSurface} {G : SurfaceGluing S} {α : StatedTangle S.punctured}
  {β : ∀ k, Tangle (G.piece k).punctured}

/-- The inverse image of an upright arc of falling height without double points consists, in each
piece, of such arcs, one above the other. -/
theorem exists_stack (h : G.IsPreimage α.toTangle β) {i₀ : Fin α.numArcs}
    (hall : ∀ w ∈ α.support, ∃ t ∈ Icc (0 : ℝ) 1, α.arc i₀ t = w)
    (hinj : InjOn (fun t => (α.arc i₀ t).proj.1) (Icc 0 1))
    (hvert : ∀ t ∈ Icc (0 : ℝ) 1, ∃ c > (0 : ℝ), (α.arc i₀ t).vector = (0, c))
    (hfall : StrictAntiOn (fun t => (α.arc i₀ t).proj.2) (Icc 0 1)) (k : Fin G.numPieces) :
    (β k).numLoops = 0 ∧ (∀ j, InjOn (fun u => ((β k).arc j u).proj.1) (Icc 0 1)) ∧
      (∀ j, ∀ u ∈ Icc (0 : ℝ) 1, ∃ c > (0 : ℝ), ((β k).arc j u).vector = (0, c)) ∧
      ∃ r : Fin (β k).numArcs → ℝ, Injective r ∧ ∀ i j, r i < r j → (β k).IsBelow i j := by
  obtain ⟨hloop, τ, hτc, hτ, huniq⟩ := h.exists_arc_times hall hinj
  have hpos : ∀ j, ∀ u ∈ Icc (0 : ℝ) 1,
      G.thickProj k ((β k).arc j u).proj = (α.arc i₀ (τ k j u)).proj := fun j u hu =>
    congrArg (·.proj) (hτ k j u hu).2
  have heq : ∀ i j, ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      ((β k).arc i u).proj.1 = ((β k).arc j v).proj.1 → i = j ∧ u = v := fun i j u hu v hv e => by
    have hτe : τ k i u = τ k j v := hinj (hτ k i u hu).1 (hτ k j v hv).1 <| by
      show (α.arc i₀ _).proj.1 = (α.arc i₀ _).proj.1
      rw [← hpos i u hu, ← hpos j v hv]
      exact congrArg (G.proj k) e
    exact (β k).isTangleBand.injective i j u hu v hv (Prod.ext e (by
      have hh := (hpos i u hu).trans (hτe ▸ (hpos j v hv).symm)
      exact (congrArg Prod.snd hh :)))
  refine ⟨hloop k, fun j u hu v hv e => (heq j j u hu v hv e).2, fun j u hu => ?_, ?_⟩
  · obtain ⟨c, hc, hv⟩ := hvert _ (hτ k j u hu).1
    have he : mfderiv thickeningModel thickeningModel (G.thickProj k) ((β k).arc j u).proj
        ((β k).arc j u).vector = ((0, c) : EuclideanSpace ℝ (Fin 2) × ℝ) :=
      (congrArg FramedPoint.vector (hτ k j u hu).2).trans hv
    rw [show mfderiv thickeningModel thickeningModel (G.thickProj k) ((β k).arc j u).proj =
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) (G.proj k) ((β k).arc j u).proj.1).prodMap
        (mfderiv 𝓘(ℝ) 𝓘(ℝ) (id : ℝ → ℝ) ((β k).arc j u).proj.2) from
      mfderiv_prodMap ((G.proj_contMDiff k).mdifferentiableAt (by simp)) mdifferentiableAt_id,
      mfderiv_id] at he
    refine ⟨c, hc, Prod.ext ((G.proj_orientation k ((β k).arc j u).proj.1).bijective.injective ?_)
      (congrArg Prod.snd he :)⟩
    exact (congrArg Prod.fst he :).trans (map_zero _).symm
  · -- the arcs with the later times are lower
    set lo : Fin (β k).numArcs → ℝ := fun j => min (τ k j 0) (τ k j 1)
    set hi : Fin (β k).numArcs → ℝ := fun j => max (τ k j 0) (τ k j 1)
    have hlt : ∀ j, lo j < hi j := fun j => min_lt_max.2 fun e =>
      zero_ne_one ((hτc k j).2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) e)
    have himg : ∀ j, Ioo (lo j) (hi j) ⊆ τ k j '' Ioo 0 1 := fun j t ht => by
      rcases le_total (τ k j 0) (τ k j 1) with h' | h'
      · refine intermediate_value_Ioo zero_le_one (hτc k j).1 ?_
        simpa [lo, hi, h'] using ht
      · refine intermediate_value_Ioo' zero_le_one (hτc k j).1 ?_
        simpa [lo, hi, h'] using ht
    have hsep : ∀ i j, i ≠ j → lo i ≤ lo j → hi i ≤ lo j ∧ lo i < lo j := fun i j hne hle => by
      have hi' : hi i ≤ lo j := by
        by_contra! h'
        obtain ⟨t, ht₁, ht₂⟩ := exists_between (lt_min h' (hlt j))
        obtain ⟨u, hu, eu⟩ := himg i ⟨hle.trans_lt ht₁, ht₂.trans_le (min_le_left _ _)⟩
        obtain ⟨v, hv, ev⟩ := himg j ⟨ht₁, ht₂.trans_le (min_le_right _ _)⟩
        exact hne (eq_of_heq (Sigma.mk.inj (huniq k i k j u hu v hv (eu.trans ev.symm))).2)
      exact ⟨hi', (hlt i).trans_le hi'⟩
    refine ⟨fun j => -lo j, fun i j e => by_contra fun hne =>
      (hsep i j hne (neg_injective e).le).2.ne (neg_injective e), fun i j hij =>
        ⟨fun u hu v hv e => ?_, fun b b' hb => ?_⟩⟩
    all_goals
      have hne : i ≠ j := fun e => hij.ne (by rw [e])
    · exact absurd (heq i j u hu v hv e).1 hne
    · have hle : hi j ≤ lo i := (hsep j i hne.symm (neg_lt_neg_iff.1 hij).le).1
      have hend : ∀ l c, τ k l (endTime c) ∈ Icc (lo l) (hi l) := fun l c => by
        cases c <;> exact ⟨by simp [lo, endTime], by simp [hi, endTime]⟩
      have hh : ∀ l c, ((β k).endPoint (l, c)).proj.2 = (α.arc i₀ (τ k l (endTime c))).proj.2 :=
        fun l c => (congrArg Prod.snd (hpos l _ (endTime_mem c)) :)
      refine lt_of_le_of_ne ?_ fun e => ?_
      · show ((β k).endPoint (i, b)).proj.2 ≤ ((β k).endPoint (j, b')).proj.2
        rw [hh, hh]
        exact hfall.antitoneOn (hτ k j _ (endTime_mem b')).1 (hτ k i _ (endTime_mem b)).1
          ((hend j b').2.trans (hle.trans (hend i b).1))
      · rcases hb with hb | hb
        · exact (β k).isTangleBand.heights_ne (i, b) (j, b')
            (fun e' => hne (congrArg Prod.fst e')) hb e
        · exact (β k).isTangleBand.heights_ne (j, b') (i, b)
            (fun e' => hne (congrArg Prod.fst e').symm) hb e.symm

variable {T : IdealTriangulation S} {Tp : ∀ k, IdealTriangulation (G.piece k)}

/-- The point of a piece lies in the first half of a side. -/
private def IsFirstHalf (Tp : ∀ k, IdealTriangulation (G.piece k)) {k : Fin G.numPieces}
    (x : (G.piece k).punctured) : Prop :=
  ∃ f m, ∃ s ∈ Ioo (0 : ℝ) 1, s < 1 / 2 ∧ (Tp k).face f (sidePath m s) = x

private lemma isFirstHalf_iff (hpiece : ∀ k, (G.piece k).IsIdealTriangle) {k : Fin G.numPieces}
    {x : (G.piece k).punctured} {f : Fin (Tp k).numFaces} {m : Fin 3} {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (e : (Tp k).face f (sidePath m s) = x) :
    IsFirstHalf Tp x ↔ s < 1 / 2 := by
  refine ⟨fun ⟨f', m', s', hs', hlt, e'⟩ => ?_, fun hlt => ⟨f, m, s, hs, hlt, e⟩⟩
  obtain ⟨-, -, rfl⟩ := (Tp k).eq_and_eq_of_face_sidePath_eq (hpiece k) hs hs' (e.trans e'.symm)
  exact hlt

private lemma exists_side (k : Fin G.numPieces) (q : (β k).End) :
    ∃ f m, ∃ s ∈ Ioo (0 : ℝ) 1, (Tp k).face f (sidePath m s) = ((β k).endPoint q).proj.1 := by
  obtain ⟨i, hi⟩ := (Tp k).exists_endOnEdge (β k) q
  obtain ⟨⟨f, m⟩, rfl⟩ := (Tp k).gluing.exists_side_eq i
  obtain ⟨z, hz, ez⟩ := ((Tp k).face_side f m).surjOn hi
  rw [← sidePath_image] at hz
  obtain ⟨s, hs, rfl⟩ := hz
  exact ⟨f, m, s, hs, ez⟩

/-- On an arc in the corners of a piece the sign passes: if a first end is `+` exactly in a last
half, then the second end is `+` exactly in a first half, unless the value of the arc is zero. -/
private lemma sign_eq_one_iff_isFirstHalf (hpiece : ∀ k, (G.piece k).IsIdealTriangle)
    {k : Fin G.numPieces} {j : Fin (β k).numArcs} {v : (β k).End → ℤˣ}
    (hdeep : ∀ u ∈ Icc (0 : ℝ) 1, ∀ f, ∀ z ∈ stdTriangle,
      (Tp k).face f z = ((β k).arc j u).proj.1 → ∃ n, 3 / 4 < stdTriangleCoord n z)
    (hcorner : ¬∃ b f n, (Tp k).EndOnEdge (β k) (j, b) ((Tp k).side f (n + 1)) ∧
      (Tp k).EndOnEdge (β k) (j, !b) ((Tp k).side f n) ∧ v (j, b) = -1 ∧ v (j, !b) = 1)
    (hturn : ¬(SameBoundaryEdge ((β k).endPoint (j, false)).proj.1
      ((β k).endPoint (j, true)).proj.1 ∧ v (j, false) = v (j, true)))
    {b : Bool} (hg : v (j, b) = 1 ↔ ¬IsFirstHalf Tp ((β k).endPoint (j, b)).proj.1) :
    v (j, !b) = 1 ↔ IsFirstHalf Tp ((β k).endPoint (j, !b)).proj.1 := by
  have hcont : ContinuousOn (fun u => ((β k).arc j u).proj.1) (Icc 0 1) :=
    continuous_fst.comp_continuousOn ((FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 2) × ℝ)
      (TangentSpace thickeningModel (M := (G.piece k).punctured × ℝ))).comp_continuousOn
        ((β k).isTangleBand.smooth j).continuousOn)
  obtain ⟨f, n, hn⟩ := (Tp k).exists_corner_of_path (hpiece k) hcont hdeep
  have hhalf : ∀ c, ∃ m, (Tp k).EndOnEdge (β k) (j, c) ((Tp k).side f m) ∧
      ((m = n ∧ IsFirstHalf Tp ((β k).endPoint (j, c)).proj.1) ∨
        (m + 1 = n ∧ ¬IsFirstHalf Tp ((β k).endPoint (j, c)).proj.1)) := fun c => by
    obtain ⟨m, s, hs, e, hc⟩ := hn _ (endTime_mem c) ((β k).isTangleBand.end_boundary j c)
    have hiff := isFirstHalf_iff hpiece (x := ((β k).endPoint (j, c)).proj.1) hs e
    refine ⟨m, ?_, hc.imp (And.imp_right hiff.2) (And.imp_right fun h' h'' => h' (hiff.1 h''))⟩
    show (((β k).endPoint (j, c)).proj.1 : (G.piece k).carrier) ∈ _
    exact e ▸ ((Tp k).face_side f m).mapsTo (sidePath_image m ▸ mem_image_of_mem _ hs)
  obtain ⟨m₀, hm₀, h₀⟩ := hhalf b
  obtain ⟨m₁, hm₁, h₁⟩ := hhalf !b
  have hsame : m₀ = m₁ → v (j, b) ≠ v (j, !b) := fun e heq => by
    refine hturn ⟨?_, ?_⟩
    · refine (Tp k).sameBoundaryEdge_of_mem_edge ((β k).isTangleBand.end_boundary j false)
        (i := (Tp k).side f m₀) ?_ ?_ <;> cases b
      exacts [hm₀, e ▸ hm₁, e ▸ hm₁, hm₀]
    · cases b
      exacts [heq, heq.symm]
  have hneg : ∀ q, v q ≠ 1 → v q = -1 := fun q => (Int.units_eq_one_or _).resolve_left
  rcases h₀ with ⟨e₀, hl₀⟩ | ⟨e₀, hl₀⟩ <;> rcases h₁ with ⟨e₁, hl₁⟩ | ⟨e₁, hl₁⟩
  · refine iff_of_true (by_contra fun h' => hsame (e₀.trans e₁.symm) ?_) hl₁
    rw [hneg _ h', hneg _ fun h'' => hg.1 h'' hl₀]
  · refine iff_of_false (fun h' => hcorner
      ⟨b, f, m₁, ?_, hm₁, hneg _ fun h'' => hg.1 h'' hl₀, h'⟩) hl₁
    rw [e₁, ← e₀]
    exact hm₀
  · refine iff_of_true (by_contra fun h' => hcorner ⟨!b, f, m₀, ?_, ?_, hneg _ h', ?_⟩) hl₁
    · rw [e₀, ← e₁]
      exact hm₁
    · rwa [Bool.not_not]
    · rw [Bool.not_not]
      exact hg.2 hl₀
  · exact iff_of_false (fun h' => hsame (add_right_cancel (e₀.trans e₁.symm))
      ((hg.2 hl₀).trans h'.symm)) hl₁

/-- At an inner time at which an arc of a piece starts, another one stops. -/
private lemma exists_partner (h : G.IsPreimage α.toTangle β) {i₀ : Fin α.numArcs}
    (hinj : InjOn (fun t => (α.arc i₀ t).proj.1) (Icc 0 1))
    {τ : ∀ k, Fin (β k).numArcs → ℝ → ℝ}
    (hτc : ∀ k j, ContinuousOn (τ k j) (Icc 0 1) ∧ InjOn (τ k j) (Icc 0 1))
    (hτ : ∀ k j, ∀ u ∈ Icc (0 : ℝ) 1, τ k j u ∈ Icc (0 : ℝ) 1 ∧
      G.framedProj k ((β k).arc j u) = α.arc i₀ (τ k j u))
    (huniq : ∀ k j k' j', ∀ u ∈ Ioo (0 : ℝ) 1, ∀ u' ∈ Ioo (0 : ℝ) 1, τ k j u = τ k' j' u' →
      (⟨k, j⟩ : Σ k, Fin (β k).numArcs) = ⟨k', j'⟩)
    {k : Fin G.numPieces} {j : Fin (β k).numArcs} {b : Bool}
    (hmid : τ k j (endTime b) ∈ Ioo (0 : ℝ) 1)
    (hstart : τ k j (endTime b) < τ k j (endTime !b)) :
    ∃ k' j' b', τ k' j' (endTime !b') < τ k' j' (endTime b') ∧
      τ k' j' (endTime b') = τ k j (endTime b) ∧
      G.thickProj k' ((β k').endPoint (j', b')).proj = G.thickProj k ((β k).endPoint (j, b)).proj ∧
      (⟨k', ((β k').endPoint (j', b')).proj.1⟩ : Σ k, (G.piece k).punctured) ≠
        ⟨k, ((β k).endPoint (j, b)).proj.1⟩ := by
  classical
  have hpos : ∀ k (q : (β k).End),
      G.thickProj k ((β k).endPoint q).proj = (α.arc i₀ (τ k q.1 (endTime q.2))).proj :=
    fun k q => congrArg (·.proj) (hτ k q.1 _ (endTime_mem _)).2
  set e : Σ k, (β k).End := ⟨k, (j, b)⟩
  have hy : endPosition β e ∈ crossings α β := Finset.mem_filter.2
    ⟨Finset.mem_image.2 ⟨e, Finset.mem_univ _, rfl⟩, fun ⟨q, hq⟩ => by
      have hb := α.isTangleBand.end_boundary q.1 q.2
      rw [show endPosition β e = (α.arc i₀ (τ k j (endTime b))).proj from hpos k (j, b)] at hq
      rw [show (α.arc q.1 (endTime q.2)).proj.1 = (α.arc i₀ (τ k j (endTime b))).proj.1 from
        congrArg Prod.fst hq] at hb
      exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
        (α.isTangleBand.arc_interior i₀ _ hmid) hb⟩
  obtain ⟨e₀, e₁, hne₀₁, hp₀, hp₁, -⟩ := exists_two_ends_over h (boundaryOverCutOrBoundary G) hy
  obtain ⟨⟨k', j', b'⟩, he'e, hp'⟩ : ∃ e', e' ≠ e ∧ endPosition β e' = endPosition β e := by
    by_cases h0 : e₀ = e
    · exact ⟨e₁, fun h1 => hne₀₁ (h0.trans h1.symm), hp₁⟩
    · exact ⟨e₀, h0, hp₀⟩
  have hte : τ k' j' (endTime b') = τ k j (endTime b) :=
    hinj (hτ k' j' _ (endTime_mem b')).1 (hτ k j _ (endTime_mem b)).1 <| by
      show (α.arc i₀ _).proj.1 = (α.arc i₀ _).proj.1
      rw [← show G.proj k' ((β k').endPoint (j', b')).proj.1 = _ from
          congrArg Prod.fst (hpos k' (j', b')),
        ← show G.proj k ((β k).endPoint (j, b)).proj.1 = _ from congrArg Prod.fst (hpos k (j, b))]
      exact congrArg Prod.fst hp'
  have hne : τ k' j' (endTime b') ≠ τ k' j' (endTime !b') := fun e => by
    have := (hτc k' j').2 (endTime_mem b') (endTime_mem (!b')) e
    cases b' <;> simp [endTime] at this
  refine ⟨k', j', b', ?_, hte, hp', fun hx => ?_⟩
  · by_contra! hle
    -- two arcs cannot start at one time
    obtain ⟨c, hc, hc'⟩ := exists_between (lt_min hstart (hte ▸ hle.lt_of_ne hne))
    have hmem : ∀ k j b, τ k j (endTime b) < c → c < τ k j (endTime !b) →
        ∃ u ∈ Ioo (0 : ℝ) 1, τ k j u = c := fun k j b h₁ h₂ => by
      cases b
      · exact intermediate_value_Ioo zero_le_one (hτc k j).1 ⟨h₁, h₂⟩
      · exact intermediate_value_Ioo' zero_le_one (hτc k j).1 ⟨h₁, h₂⟩
    obtain ⟨u, hu, eu⟩ := hmem k j b hc (hc'.trans_le (min_le_left _ _))
    obtain ⟨u', hu', eu'⟩ := hmem k' j' b' (hte ▸ hc) (hc'.trans_le (min_le_right _ _))
    obtain ⟨rfl, hj⟩ := Sigma.mk.inj (huniq k j k' j' u hu u' hu' (eu.trans eu'.symm))
    obtain rfl := eq_of_heq hj
    rcases eq_or_ne b' b with rfl | hb
    · exact he'e rfl
    · rw [Bool.eq_not.2 hb.symm] at hstart
      exact hstart.not_ge (by rw [Bool.not_not, hte, ← hte] at *; exact hle)
  · obtain ⟨rfl, hx'⟩ := Sigma.mk.inj hx
    exact he'e (congrArg (Sigma.mk k') ((β k').endPoint_injective
      (Prod.ext (eq_of_heq hx') (congrArg Prod.snd hp' :))))

/-- An arc that starts in a last half with `+`, ends in a first half with `-` and changes halves
at the cuts has, in every compatible state, a piece with value zero. -/
theorem exists_zero_arc (hpiece : ∀ k, (G.piece k).IsIdealTriangle)
    (h : G.IsPreimage α.toTangle β) {i₀ : Fin α.numArcs}
    (hall : ∀ w ∈ α.support, ∃ t ∈ Icc (0 : ℝ) 1, α.arc i₀ t = w)
    (hinj : InjOn (fun t => (α.arc i₀ t).proj.1) (Icc 0 1))
    (hdeep : ∀ k f, ∀ z ∈ stdTriangle, ∀ x : (G.piece k).punctured, (Tp k).face f z = x →
      G.proj k x ∈ (fun t => (α.arc i₀ t).proj.1) '' Icc 0 1 → ∃ n, 3 / 4 < stdTriangleCoord n z)
    (hglue : ∀ k f m, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ (x : (G.piece k).punctured) (k' : Fin G.numPieces)
      f' m', ∀ s' ∈ Ioo (0 : ℝ) 1, ∀ x' : (G.piece k').punctured,
        (Tp k).face f (sidePath m s) = x → (Tp k').face f' (sidePath m' s') = x' →
        G.proj k x = G.proj k' x' → G.proj k x ∈ (fun t => (α.arc i₀ t).proj.1) '' Icc 0 1 →
        (⟨k, x⟩ : Σ j, (G.piece j).punctured) ≠ ⟨k', x'⟩ → (s < 1 / 2 ↔ ¬s' < 1 / 2))
    (hfirst : ∀ k f m, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ x : (G.piece k).punctured,
      (Tp k).face f (sidePath m s) = x → G.proj k x = (α.arc i₀ 0).proj.1 → ¬s < 1 / 2)
    (hlast : ∀ k f m, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ x : (G.piece k).punctured,
      (Tp k).face f (sidePath m s) = x → G.proj k x = (α.arc i₀ 1).proj.1 → s < 1 / 2)
    (hplus : α.state (i₀, false) = 1) (hminus : α.state (i₀, true) = -1)
    {σ : ∀ k, (β k).End → ℤˣ} (hσ : G.IsCompatibleState α β σ) :
    ∃ k j, (∃ b f n, (Tp k).EndOnEdge (β k) (j, b) ((Tp k).side f (n + 1)) ∧
        (Tp k).EndOnEdge (β k) (j, !b) ((Tp k).side f n) ∧
        σ k (j, b) = -1 ∧ σ k (j, !b) = 1) ∨
      (SameBoundaryEdge ((β k).endPoint (j, false)).proj.1 ((β k).endPoint (j, true)).proj.1 ∧
        σ k (j, false) = σ k (j, true)) := by
  classical
  obtain ⟨-, τ, hτc, hτ, huniq⟩ := h.exists_arc_times hall hinj
  by_contra hno
  push Not at hno
  have hpos : ∀ k (q : (β k).End),
      G.thickProj k ((β k).endPoint q).proj = (α.arc i₀ (τ k q.1 (endTime q.2))).proj :=
    fun k q => congrArg (·.proj) (hτ k q.1 _ (endTime_mem _)).2
  have hpos₁ : ∀ k (q : (β k).End),
      G.proj k ((β k).endPoint q).proj.1 = (α.arc i₀ (τ k q.1 (endTime q.2))).proj.1 :=
    fun k q => congrArg Prod.fst (hpos k q)
  -- the ends at which an arc stops are positive exactly in the first halves
  have hpass : ∀ k j b,
      (σ k (j, b) = 1 ↔ ¬IsFirstHalf Tp ((β k).endPoint (j, b)).proj.1) →
        (σ k (j, !b) = 1 ↔ IsFirstHalf Tp ((β k).endPoint (j, !b)).proj.1) := fun k j b hg => by
    refine sign_eq_one_iff_isFirstHalf hpiece (fun u hu f z hz e => hdeep k f z hz _ e
      ⟨τ k j u, (hτ k j u hu).1, (congrArg (fun w => w.proj.1) (hτ k j u hu).2).symm⟩)
      (fun ⟨c, f, n, h₁, h₂, h₃, h₄⟩ => (hno k j).1 c f n h₁ h₂ h₃ h₄)
      (fun h' => (hno k j).2 h'.1 h'.2) hg
  have hkey : ∀ k j b, τ k j (endTime !b) < τ k j (endTime b) →
      (σ k (j, b) = 1 ↔ IsFirstHalf Tp ((β k).endPoint (j, b)).proj.1) := by
    by_contra! hex
    obtain ⟨k₁, j₁, b₁, hb₁, hbad₁⟩ := hex
    set bad := Finset.univ.filter fun e : Σ k, (β k).End =>
      τ e.1 e.2.1 (endTime !e.2.2) < τ e.1 e.2.1 (endTime e.2.2) ∧
        ¬(σ e.1 e.2 = 1 ↔ IsFirstHalf Tp ((β e.1).endPoint e.2).proj.1)
    obtain ⟨⟨k, j, b⟩, he, hmin⟩ := bad.exists_min_image
      (fun e => τ e.1 e.2.1 (endTime e.2.2)) ⟨⟨k₁, (j₁, b₁)⟩, Finset.mem_filter.2
        ⟨Finset.mem_univ _, hb₁, fun h' => by tauto⟩⟩
    obtain ⟨-, hlt, hbad⟩ := Finset.mem_filter.1 he
    dsimp only at hlt hbad hmin
    refine hbad ?_
    rw [← Bool.not_not b]
    refine hpass k j (!b) ?_
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (hτ k j _ (endTime_mem (!b))).1 with h0 | h1 | hmid
    · obtain ⟨f, m, s, hs, ez⟩ := exists_side (Tp := Tp) k ((j, !b) : (β k).End)
      rw [hσ.2 k (j, !b) (i₀, false) ((hpos k (j, !b)).trans (by rw [h0]; rfl)), hplus]
      refine iff_of_true rfl fun hl => hfirst k f m s hs _ ez ?_
        ((isFirstHalf_iff hpiece hs ez).1 hl)
      rw [hpos₁, h0]
    · exact absurd (hlt.trans_le (hτ k j _ (endTime_mem b)).1.2) h1.ge.not_gt
    obtain ⟨k', j', b', hlt', hte, hp', hxne⟩ :=
      exists_partner h hinj hτc hτ huniq hmid (by rwa [Bool.not_not])
    have hg' : σ k' (j', b') = 1 ↔ IsFirstHalf Tp ((β k').endPoint (j', b')).proj.1 :=
      by_contra fun hb => (hmin ⟨k', (j', b')⟩ (Finset.mem_filter.2
        ⟨Finset.mem_univ _, hlt', hb⟩)).not_gt (hte ▸ hlt)
    obtain ⟨f, m, s, hs, ez⟩ := exists_side (Tp := Tp) k ((j, !b) : (β k).End)
    obtain ⟨f', m', s', hs', ez'⟩ := exists_side (Tp := Tp) k' ((j', b') : (β k').End)
    rw [← hσ.1 k' (j', b') k (j, !b) hp', hg', isFirstHalf_iff hpiece hs ez,
      isFirstHalf_iff hpiece hs' ez']
    exact hglue k' f' m' s' hs' _ k f m s hs _ ez' ez (congrArg Prod.fst hp' :)
      ⟨_, (hτ k' j' _ (endTime_mem b')).1, (hpos₁ k' (j', b')).symm⟩ hxne
  -- the last end
  obtain ⟨k, ⟨j, b⟩, hq⟩ : ∃ k, ∃ q : (β k).End,
      G.thickProj k ((β k).endPoint q).proj = (α.endPoint (i₀, true)).proj :=
    exists_end_over h (i₀, true)
  have he1 : τ k j (endTime b) = 1 := hinj (hτ k j _ (endTime_mem b)).1
    (right_mem_Icc.2 zero_le_one) <| by
      show (α.arc i₀ _).proj.1 = (α.arc i₀ 1).proj.1
      rw [← show G.proj k ((β k).endPoint (j, b)).proj.1 = _ from hpos₁ k (j, b)]
      exact congrArg Prod.fst hq
  have hlt : τ k j (endTime !b) < τ k j (endTime b) :=
    lt_of_le_of_ne (he1.symm ▸ (hτ k j _ (endTime_mem (!b))).1.2) fun e => by
      have := (hτc k j).2 (endTime_mem (!b)) (endTime_mem b) e
      cases b <;> simp [endTime] at this
  obtain ⟨f, m, s, hs, ez⟩ := exists_side (Tp := Tp) k ((j, b) : (β k).End)
  have h1 := (hkey k j b hlt).2 ((isFirstHalf_iff hpiece hs ez).2
    (hlast k f m s hs _ ez (by rw [hpos₁, he1])))
  rw [hσ.2 k (j, b) (i₀, true) hq, hminus] at h1
  exact absurd h1 (by decide)

end Canon.SurfaceGluing.IsPreimage
