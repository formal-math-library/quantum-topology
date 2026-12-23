/-
Tests of boundary diagrams and boundary elements.
-/
import Canon.Skein.ReducedStated.BoundaryElement
import Canon.Lemmas.Skein.BigonBoundaryElement
import Canon.Lemmas.Skein.BigonCornerDiagram
import Canon.Lemmas.Skein.BigonPunctureDirection
import Canon.Lemmas.Skein.CornerDiagram
import Canon.Lemmas.Skein.PuncturedBadArcs
import Canon.Lemmas.Skein.PuncturedInversion
import Canon.Lemmas.Skein.F9
import Canon.Lemmas.Skein.OneEdge
import Canon.Lemmas.Skein.StatedReflection.Map
import Canon.Skein.Bigon.Sanity
import Canon.Skein.ReducedStated.Sanity

/-!
# Tests of boundary elements

* A boundary diagram has ends, all with its state and none with the other one; its component is
  the union of the edges under its ends; every edge of the component carries ends over exactly two
  points, and the ends over the first lie below those over the second.  The empty tangle is no
  boundary diagram and a surface without boundary has none.
* Two systems of heights in the order `o⁺` give the same boundary element.
* The monogon with an interior puncture has a boundary diagram with one arc, whose lower end
  comes first along the edge; the puncture of a monogon has a chart.
* Points of the sector that the standard curve cuts off.
* The bigon: a boundary diagram with two arcs; its component is necessarily the whole boundary,
  so one edge alone is no component; a single corner arc is no boundary diagram.  The two
  boundary elements `s⁺` and `s⁻` are different, and neither vanishes in the reduced stated skein
  algebra.
* All ends of a boundary diagram have the state `ε`, so its state sum over the boundary has the
  sign of `ε`: the boundary element of the bigon for one state is no boundary element for the
  other state, in the stated and in the reduced algebra, and neither the empty component nor one
  edge of the bigon has a boundary element.
* The height order `o⁺` is asked: the two corner arcs of the bigon, with the end that comes first
  along an edge raised above the end that comes second, form a tangle that is no boundary
  diagram.
* The bigon as the strip `[0, 1] × ℝ`, with its stated skein algebra `O_{q²}(SL(2))`: the boundary
  elements are `q a²` and `q d²`.  With the opposite order `o⁻` of heights the diagrams have the
  classes `q⁻¹ a²` and `q⁻¹ d²`, which are different in the reduced algebra when `q² ≠ 1`.  In the
  reduced algebra both boundary elements are central and their product is `q²`.
-/

namespace Skein.BoundaryElementSanity

open Set
open scoped Manifold ContDiff

open PuncturedHalfPlane

/-- A point of the lower standard end lies over `(0, -1)`. -/
theorem fst_of_mem_cornerStart {q : EuclideanHalfSpace 2 × ℝ} (hq : q ∈ cornerStart) :
    q.1 = ⟨!₂[0, -1], by simp⟩ :=
  ext_val (by simpa using hq.1) (by simpa using hq.2.1)

/-- A point of the higher standard end lies over `(0, 1)`. -/
theorem fst_of_mem_cornerEnd {q : EuclideanHalfSpace 2 × ℝ} (hq : q ∈ cornerEnd) :
    q.1 = ⟨!₂[0, 1], by simp⟩ :=
  ext_val (by simpa using hq.1) (by simpa using hq.2.1)

/-- The sector that the standard curve cuts off contains `(1/8, 0)` and the two ends of the
curve, and neither the origin nor the point `(1, 0)`. -/
theorem cornerSector_points :
    pt (1 / 8) 0 (by norm_num) ∈ cornerSector ∧ pt 0 1 le_rfl ∈ cornerSector ∧
      pt 1 0 zero_le_one ∉ cornerSector ∧ pt 0 0 le_rfl ∉ cornerSector := by
  refine ⟨⟨ne_zero_of_val (Or.inl (by norm_num)), by norm_num⟩,
    ⟨ne_zero_of_val (Or.inr (by norm_num)), by norm_num⟩, fun h => ?_,
    fun h => h.1 (ext_val (by simp; rfl) (by simp; rfl))⟩
  have := h.2
  norm_num at this

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {C : Set S} {ε : ℤˣ} {T : StatedTangle I (I.boundary S) ℤˣ}

/-- A boundary diagram has an end with its state, and none with the other state. -/
theorem ends_of_isBoundaryDiagram (h : T.IsBoundaryDiagram o C ε) :
    (T.1.2 ε).Nonempty ∧ T.1.2 (-ε) = ∅ ∧ C.Nonempty := by
  obtain ⟨n, hn, ψ, f, hψ, -, -, -, hC, -, -, -, hE⟩ := h
  have hs : ((⟨!₂[0, -1], by simp⟩ : EuclideanHalfSpace 2), (0 : ℝ)) ∈ cornerStart :=
    ⟨by simp, by simp, by norm_num⟩
  rw [hE]
  refine ⟨⟨_, rfl, ⟨0, hn⟩, mem_image_of_mem _ (Or.inl hs)⟩, ?_, ?_⟩
  · exact eq_empty_iff_forall_notMem.2 fun p hp => units_ne_neg_self ε hp.1.symm
  · rw [hC]
    exact ⟨_, mem_iUnion.2 ⟨⟨0, hn⟩, mem_connectedComponentIn
      (((hψ ⟨0, hn⟩).2.2.2 _ (ne_zero_of_val (Or.inr (by simp)))).2 (by simp))⟩⟩

/-- A tangle is a boundary diagram for at most one of the two states. -/
theorem state_eq_of_isBoundaryDiagram {C' : Set S} {ε' : ℤˣ} (h : T.IsBoundaryDiagram o C ε)
    (h' : T.IsBoundaryDiagram o C' ε') : ε' = ε := by
  by_contra hne
  obtain rfl : ε' = -ε := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;>
      rcases Int.units_eq_one_or ε' with rfl | rfl <;>
      first
        | exact absurd rfl hne
        | decide
  have := (ends_of_isBoundaryDiagram h').1
  rw [(ends_of_isBoundaryDiagram h).2.1] at this
  exact not_nonempty_empty this

/-- The component of a boundary diagram is the union of the edges under its ends. -/
theorem component_eq_of_isBoundaryDiagram (h : T.IsBoundaryDiagram o C ε) :
    C = ⋃ p ∈ T.1.2 ε, connectedComponentIn (I.boundary S) p.1 := by
  obtain ⟨n, hn, ψ, f, -, -, -, hcyc, hC, -, -, -, hE⟩ := h
  rw [hC, hE]
  ext x
  simp only [mem_iUnion, mem_ofPred_eq, true_and]
  constructor
  · rintro ⟨j, hx⟩
    exact ⟨(ψ j ⟨!₂[0, -1], by simp⟩, f j 0),
      ⟨j, (⟨!₂[0, -1], by simp⟩, 0), Or.inl ⟨by simp, by simp, by norm_num⟩, rfl⟩, hx⟩
  · rintro ⟨_, ⟨j, q, hq | hq, rfl⟩, hx⟩
    · refine ⟨j, ?_⟩
      rw [Prod.map_fst, fst_of_mem_cornerStart hq] at hx
      exact hx
    · refine ⟨(finRotate n).symm j, ?_⟩
      rw [Prod.map_fst, fst_of_mem_cornerEnd hq] at hx
      rw [hcyc, Equiv.apply_symm_apply]
      exact hx

/-- **Every edge of the component carries the ends over exactly two of its points, in increasing
order of heights.** -/
theorem two_ends_on_edge (h : T.IsBoundaryDiagram o C ε) {x : S} (hx : x ∈ C) :
    ∃ a b : S, a ≠ b ∧
      connectedComponentIn (I.boundary S) a = connectedComponentIn (I.boundary S) x ∧
      connectedComponentIn (I.boundary S) b = connectedComponentIn (I.boundary S) x ∧
      (∃ p ∈ T.1.2 ε, p.1 = a) ∧ (∃ p ∈ T.1.2 ε, p.1 = b) ∧
      (∀ p ∈ T.1.2 ε, connectedComponentIn (I.boundary S) p.1 =
        connectedComponentIn (I.boundary S) x → p.1 = a ∨ p.1 = b) ∧
      ∀ p ∈ T.1.2 ε, ∀ q ∈ T.1.2 ε, p.1 = a → q.1 = b → p.2 < q.2 := by
  obtain ⟨n, hn, ψ, f, hψ, hdisj, hinj, hcyc, hC, hf, hord, -, hE⟩ := h
  rw [hC, mem_iUnion] at hx
  obtain ⟨j, hxj⟩ := hx
  have hedge : leavingEdge I (ψ j) = connectedComponentIn (I.boundary S) x :=
    connectedComponentIn_eq hxj
  have hm0 : (⟨!₂[0, -1], by simp⟩ : EuclideanHalfSpace 2) ∈ cornerSector :=
    ⟨ne_zero_of_val (Or.inr (by simp)), by norm_num⟩
  have hm1 : (⟨!₂[0, 1], by simp⟩ : EuclideanHalfSpace 2) ∈ cornerSector :=
    ⟨ne_zero_of_val (Or.inr (by simp)), by norm_num⟩
  have hsub : cornerSector ⊆ standardHalfDisc \ {0} := by
    intro y hy
    have h0 : 0 ≤ y.val 0 := y.2
    have h1 := hy.2
    refine ⟨fun k => ?_, hy.1⟩
    fin_cases k
    · change |y.val 0| ≤ 3
      rw [abs_of_nonneg h0]
      nlinarith [sq_nonneg (y.val 1)]
    · change |y.val 1| ≤ 3
      nlinarith [sq_abs (y.val 1), abs_nonneg (y.val 1)]
  have hsame : ∀ i k : Fin n, ∀ y ∈ cornerSector, ∀ z ∈ cornerSector, ψ i y = ψ k z →
      i = k ∧ y = z := by
    intro i k y hy z hz e
    obtain rfl : i = k := by
      by_contra hik
      exact disjoint_left.1 (hdisj hik) (mem_image_of_mem _ hy) ⟨z, hz, e.symm⟩
    exact ⟨rfl, congrArg Subtype.val
      ((hψ i).2.2.1.injective (a₁ := ⟨y, hsub hy⟩) (a₂ := ⟨z, hsub hz⟩) e)⟩
  have hval : (⟨!₂[0, -1], by simp⟩ : EuclideanHalfSpace 2) ≠ ⟨!₂[0, 1], by simp⟩ := fun e => by
    have := congrArg (fun z : EuclideanHalfSpace 2 => z.val 1) e
    simp at this
    norm_num at this
  refine ⟨ψ j ⟨!₂[0, -1], by simp⟩, ψ (finRotate n j) ⟨!₂[0, 1], by simp⟩,
    fun e => hval (hsame _ _ _ hm0 _ hm1 e).2, hedge, (hcyc j).symm.trans hedge, ?_, ?_, ?_, ?_⟩
  · refine ⟨(ψ j ⟨!₂[0, -1], by simp⟩, f j 0), ?_, rfl⟩
    rw [hE]
    exact ⟨rfl, j, (⟨!₂[0, -1], by simp⟩, 0), Or.inl ⟨by simp, by simp, by norm_num⟩, rfl⟩
  · refine ⟨(ψ (finRotate n j) ⟨!₂[0, 1], by simp⟩, f (finRotate n j) 1), ?_, rfl⟩
    rw [hE]
    exact ⟨rfl, finRotate n j, (⟨!₂[0, 1], by simp⟩, 1), Or.inr ⟨by simp, by simp, by norm_num⟩,
      rfl⟩
  · rw [hE]
    rintro _ ⟨-, k, q, hq | hq, rfl⟩ hcc <;> rw [Prod.map_fst] at hcc ⊢
    · rw [fst_of_mem_cornerStart hq] at hcc ⊢
      obtain rfl : k = j := hinj (hcc.trans hedge.symm)
      exact Or.inl rfl
    · rw [fst_of_mem_cornerEnd hq] at hcc ⊢
      have h1 : leavingEdge I (ψ ((finRotate n).symm k)) = leavingEdge I (ψ j) := by
        rw [hcyc, Equiv.apply_symm_apply]
        exact hcc.trans hedge.symm
      obtain rfl : (finRotate n).symm k = j := hinj h1
      rw [Equiv.apply_symm_apply]
      exact Or.inr rfl
  · rw [hE]
    rintro _ ⟨-, k, q, hq, rfl⟩ _ ⟨-, k', q', hq', rfl⟩ ha hb
    rw [Prod.map_fst] at ha hb
    rcases hq with hq | hq
    · rw [fst_of_mem_cornerStart hq] at ha
      obtain ⟨rfl, -⟩ := hsame _ _ _ hm0 _ hm0 ha
      rcases hq' with hq' | hq'
      · rw [fst_of_mem_cornerStart hq'] at hb
        exact absurd (hsame _ _ _ hm0 _ hm1 hb).2 hval
      · rw [fst_of_mem_cornerEnd hq'] at hb
        obtain ⟨rfl, -⟩ := hsame _ _ _ hm1 _ hm1 hb
        rw [Prod.map_snd, Prod.map_snd]
        have h1 := (abs_le.1 hq.2.2).2
        have h2 := (abs_le.1 hq'.2.2).1
        exact ((strictMono_of_deriv_pos (hf k).2).monotone h1).trans_lt ((hord k).trans_le
          ((strictMono_of_deriv_pos (hf _).2).monotone (by linarith)))
    · rw [fst_of_mem_cornerEnd hq] at ha
      exact absurd (hsame _ _ _ hm1 _ hm0 ha).2 (Ne.symm hval)

/-- The empty tangle is no boundary diagram. -/
theorem not_isBoundaryDiagram_empty :
    ¬(StatedTangle.empty I (I.boundary S) ℤˣ).IsBoundaryDiagram o C ε := by
  intro h
  obtain ⟨n, hn, ψ, f, -, -, -, -, -, -, -, hB, -⟩ := h
  have hp : ((⟨!₂[0, -1], by simp⟩ : EuclideanHalfSpace 2), (0 : ℝ)) ∈ cornerArc :=
    ⟨by simp, by simp⟩
  have : Prod.map (ψ ⟨0, hn⟩) (f ⟨0, hn⟩) ((⟨!₂[0, -1], by simp⟩ : EuclideanHalfSpace 2), (0 : ℝ))
      ∈ (StatedTangle.empty I (I.boundary S) ℤˣ).1.1 := by
    rw [hB]
    exact mem_iUnion.2 ⟨⟨0, hn⟩, mem_image_of_mem _ hp⟩
  exact this

/-- A surface without boundary has no boundary diagram. -/
theorem not_isBoundaryDiagram_of_boundary_eq_empty (hS : I.boundary S = ∅) :
    ¬T.IsBoundaryDiagram o C ε := by
  rintro ⟨n, hn, ψ, f, hψ, -⟩
  have := ((hψ ⟨0, hn⟩).2.2.2 (⟨!₂[0, -1], by simp⟩ : EuclideanHalfSpace 2)
    (ne_zero_of_val (Or.inr (by simp)))).2 (by simp)
  rw [hS] at this
  exact this

variable [FiniteDimensional ℝ E] {R : Type*} [CommRing R] {r : Rˣ}

/-- The quotient map carries the boundary elements of the stated skein algebra onto those of the
reduced one. -/
theorem isBoundaryElement_reduced_iff (x : ReducedStatedSkein o R r) :
    ReducedStatedSkein.IsBoundaryElement o R r C ε x ↔
      ∃ y, StatedSkein.IsBoundaryElement o R r C ε y ∧
        ReducedStatedSkein.ofStatedSkein o R r y = x :=
  ⟨fun ⟨T, hT, hx⟩ => ⟨_, ⟨T, hT, rfl⟩, hx.symm⟩,
    fun ⟨_, ⟨T, hT, hy⟩, hx⟩ => ⟨T, hT, by rw [← hx, hy]⟩⟩

/-- The empty component has no boundary element, in the stated or in the reduced stated skein
algebra. -/
theorem not_isBoundaryElement_empty_component (x : StatedSkein o R r)
    (y : ReducedStatedSkein o R r) :
    ¬StatedSkein.IsBoundaryElement o R r ∅ ε x ∧
      ¬ReducedStatedSkein.IsBoundaryElement o R r ∅ ε y :=
  ⟨fun ⟨_, hT, _⟩ => not_nonempty_empty (ends_of_isBoundaryDiagram hT).2.2,
    fun ⟨_, hT, _⟩ => not_nonempty_empty (ends_of_isBoundaryDiagram hT).2.2⟩

omit [FiniteDimensional ℝ E] in
/-- **The state sum of a boundary diagram over the boundary has the sign of its state.** -/
theorem stateSum_mul_pos [T2Space S] (h : T.IsBoundaryDiagram o C ε) :
    0 < (ε : ℤ) * T.stateSum (I.boundary S) := by
  obtain ⟨n', m', c', a', σ, ha, -, he⟩ := T.2
  obtain ⟨⟨p, hp⟩, hneg, -⟩ := ends_of_isBoundaryDiagram h
  have hm : 0 < m' := by
    rw [he] at hp
    obtain ⟨j, -⟩ := hp
    exact j.pos
  have hσ : ∀ (j : Fin m') (b : Bool), σ j b = ε := by
    intro j b
    by_contra hne
    have hb : σ j b = -ε := by
      rcases Int.units_eq_one_or ε with rfl | rfl <;>
        rcases Int.units_eq_one_or (σ j b) with e | e <;>
        first
          | exact absurd e hne
          | simpa using e
    have hmem : a' j (endParam b, 0) ∈ T.1.2 (-ε) := by
      rw [he]
      refine ⟨j, 0, ⟨by norm_num, by norm_num⟩, ?_⟩
      cases b
      · exact Or.inl ⟨hb, rfl⟩
      · exact Or.inr ⟨hb, rfl⟩
    rw [hneg] at hmem
    exact hmem
  rw [T.stateSum_eq ha he, paramStateSum, Finset.mul_sum]
  refine Finset.sum_pos (fun e _ => ?_) ⟨(⟨0, hm⟩, false), Finset.mem_univ _⟩
  have hX : (a' e.1 (endParam e.2, 0)).1 ∈ I.boundary S :=
    (ha.2.1 e.1 _ (by cases e.2 <;> simp [endParam]) 0 ⟨by norm_num, by norm_num⟩).1
  rw [if_pos hX, hσ]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num

/-- **The heights within the order `o⁺` do not matter**: for given corners, the stated tangles at
any two such systems of heights are boundary diagrams and have one class. -/
theorem exists_isBoundaryDiagram_heights {n : ℕ} (hn : 0 < n)
    {ψ : Fin n → EuclideanHalfSpace 2 → S} (hψ : ∀ j, IsOrientedCorner o (ψ j))
    (hdisj : Pairwise fun i j => Disjoint (ψ i '' cornerSector) (ψ j '' cornerSector))
    (hinj : Function.Injective fun j => leavingEdge I (ψ j))
    (hcyc : ∀ j, leavingEdge I (ψ j) = arrivingEdge I (ψ (finRotate n j)))
    {f g : Fin n → ℝ → ℝ} (hf : ∀ j, IsHeightChange (f j))
    (hfo : ∀ j, f j (1 / 4) < f (finRotate n j) (3 / 4)) (hg : ∀ j, IsHeightChange (g j))
    (hgo : ∀ j, g j (1 / 4) < g (finRotate n j) (3 / 4)) (ε : ℤˣ) :
    ∃ x : StatedSkein o R r, ∃ T T' : StatedTangle I (I.boundary S) ℤˣ,
      T.IsBoundaryDiagram o (⋃ j, leavingEdge I (ψ j)) ε ∧
      T'.IsBoundaryDiagram o (⋃ j, leavingEdge I (ψ j)) ε ∧
      T.1.1 = ⋃ j, Prod.map (ψ j) (f j) '' cornerArc ∧
      T'.1.1 = ⋃ j, Prod.map (ψ j) (g j) '' cornerArc ∧
      StatedSkein.mk o R r T = x ∧ StatedSkein.mk o R r T' = x :=
  ⟨_, _, _, isBoundaryDiagram_diagramTangle hn hψ hdisj hinj hcyc hf hfo ε,
    isBoundaryDiagram_diagramTangle hn hψ hdisj hinj hcyc hg hgo ε, diagramTangle_bands hψ _ ε,
    diagramTangle_bands hψ _ ε, rfl,
    (StatedSkein.mk_diagramTangle_eq hψ hdisj hinj hcyc hf hfo hg hgo R r ε).symm⟩

end General

/-! ### One puncture on the component -/

section OneEdge

/-- **The monogon with an interior puncture** has a boundary diagram with one arc for each of the
two states; its end at height `0` comes before its end at height `1` along the edge, in the
direction of decreasing second coordinate. -/
theorem exists_isBoundaryDiagram_oneEdge (ε : ℤˣ) :
    let b := fun s : ℝ => OneEdge.chart (bd s)
    ∃ T : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary OneEdge.surface) ℤˣ,
      T.IsBoundaryDiagram (halfPlaneOrientation.restrictOpens OneEdge.surface)
        ((𝓡∂ 2).boundary OneEdge.surface) ε ∧
      (b (-1), (0 : ℝ)) ∈ T.1.2 ε ∧ (b 1, (1 : ℝ)) ∈ T.1.2 ε ∧
      (b 1 : EuclideanHalfSpace 2).val 1 < (b (-1) : EuclideanHalfSpace 2).val 1 := by
  intro b
  have hψ := OneEdge.chart_spec
  have hmem : ∀ s : ℝ, s ≠ 0 → ∀ y : EuclideanHalfSpace 2, y.val 0 = 0 → y.val 1 = s →
      OneEdge.chart y ∈ (𝓡∂ 2).boundary OneEdge.surface := fun s hs y h0 h1 =>
    (hψ.2.2.2.1 _ (ne_zero_of_val (Or.inr (by rwa [h1])))).2 h0
  let ψ : Fin 1 → EuclideanHalfSpace 2 → OneEdge.surface := fun _ => OneEdge.chart
  have hd : Pairwise fun i j : Fin 1 =>
      Disjoint (ψ i '' cornerSector) (ψ j '' cornerSector) := fun i j hij =>
    absurd (Subsingleton.elim i j) hij
  have hcyc : ∀ j : Fin 1, leavingEdge (𝓡∂ 2) (ψ j) =
      arrivingEdge (𝓡∂ 2) (ψ (finRotate 1 j)) := fun j =>
    OneEdge.connectedComponentIn_boundary_eq (hmem (-1) (by norm_num) _ (by simp) (by simp))
      (hmem 1 one_ne_zero _ (by simp) (by simp))
  have h := isBoundaryDiagram_diagramTangle (f := fun _ => id) one_pos
    (fun _ => hψ) hd (fun i j _ => Subsingleton.elim i j) hcyc
    (fun _ => ⟨contDiff_id, fun x => by simp⟩) (fun _ => by norm_num) ε
  have hC : (⋃ j, leavingEdge (𝓡∂ 2) (ψ j)) = (𝓡∂ 2).boundary OneEdge.surface := by
    refine Subset.antisymm (iUnion_subset fun j => connectedComponentIn_subset _ _) fun x hx => ?_
    exact mem_iUnion.2 ⟨0, by
      rw [leavingEdge, OneEdge.connectedComponentIn_boundary_eq
        (hmem (-1) (by norm_num) _ (by simp) (by simp)) hx]
      exact mem_connectedComponentIn hx⟩
  rw [hC] at h
  refine ⟨_, h, ?_, ?_, ?_⟩
  · change _ ∈ bandEnds _ (fun _ _ => ε) ε
    rw [bandEnds_diagramBand]
    exact ⟨rfl, 0, (bd (-1), 0), Or.inl ⟨by simp [bd], by simp [bd], by norm_num⟩, rfl⟩
  · change _ ∈ bandEnds _ (fun _ _ => ε) ε
    rw [bandEnds_diagramBand]
    exact ⟨rfl, 0, (bd 1, 1), Or.inr ⟨by simp [bd], by simp [bd], by norm_num⟩, rfl⟩
  · simp only [b]
    rw [OneEdge.coe_chart (bd_ne_zero one_ne_zero),
      OneEdge.coe_chart (bd_ne_zero (by norm_num)), OneEdge.loopMap_val_one,
      OneEdge.loopMap_val_one]
    have h := Real.arctan_pos.2 one_pos
    have hn : ∀ s : ℝ, s ≠ 0 → 0 < OneEdge.normSq (OneEdge.atan₂ (bd s).1) := fun s hs =>
      OneEdge.normSq_atan₂_pos (OneEdge.val_ne (bd_ne_zero hs))
    have hv : ∀ s : ℝ, (bd s).val 1 = s := fun s => by simp [bd]
    rw [hv, hv, Real.arctan_neg, neg_neg]
    exact (div_neg_of_neg_of_pos (by linarith) (hn 1 one_ne_zero)).trans
      (div_pos h (hn (-1) (by norm_num)))

/-- The empty set is no component with a boundary diagram. -/
theorem not_exists_isBoundaryDiagram_empty_component :
    ¬∃ T : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary OneEdge.surface) ℤˣ,
      T.IsBoundaryDiagram (halfPlaneOrientation.restrictOpens OneEdge.surface) ∅ 1 :=
  fun ⟨_, h⟩ => not_nonempty_empty (ends_of_isBoundaryDiagram h).2.2

/-- The empty component of the monogon with an interior puncture has no boundary element over
`ℤ`, in either algebra. -/
theorem not_exists_isBoundaryElement_empty_oneEdge :
    ¬(∃ x, StatedSkein.IsBoundaryElement (halfPlaneOrientation.restrictOpens OneEdge.surface)
          ℤ 1 ∅ 1 x) ∧
      ¬∃ y, ReducedStatedSkein.IsBoundaryElement
          (halfPlaneOrientation.restrictOpens OneEdge.surface) ℤ 1 ∅ 1 y :=
  ⟨fun ⟨_, _, hT, _⟩ => not_exists_isBoundaryDiagram_empty_component ⟨_, hT⟩,
    fun ⟨_, _, hT, _⟩ => not_exists_isBoundaryDiagram_empty_component ⟨_, hT⟩⟩

/-- The point at infinity of the half-plane, the puncture of a monogon, has a chart: the
inversion. -/
theorem isPunctureChart_monogon :
    IsPunctureChart halfPlaneOrientation PuncturedInversion.inv := by
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  refine ⟨PuncturedInversion.contMDiffOn_inv, fun x hx => PuncturedInversion.preservesAt_inv hx,
    ?_, fun x hx => ?_⟩
  · have hval : (standardHalfDisc \ {0}).domRestrict PuncturedInversion.inv =
        (Subtype.val : puncturedHalfPlane → EuclideanHalfSpace 2) ∘
          (standardHalfDisc \ {0}).domRestrict (incl ∘ PuncturedInversion.inv) :=
      funext fun x => (coe_incl (PuncturedInversion.inv_ne_zero x.2.2)).symm
    refine ⟨?_, ?_⟩
    · rw [hval]
      exact Topology.IsEmbedding.subtypeVal.comp
        PuncturedInversion.isOrientedCorner_incl_comp_inv.2.2.1.isEmbedding
    · set N : Set (EuclideanHalfSpace 2) := {y | 1 / 100 ≤ y.val 0 ^ 2 + y.val 1 ^ 2}
      have hN : IsClosed N := isClosed_le continuous_const
        ((((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val).pow 2).add
          (continuous_val_one.pow 2))
      have hN0 : ∀ y ∈ N, y ≠ 0 := by
        rintro y hy rfl
        have hv : ∀ i, (0 : EuclideanHalfSpace 2).val i = 0 := fun i => rfl
        simp [N, hv] at hy
        linarith
      have hR : IsClosed (N ∩ PuncturedInversion.inv ⁻¹' standardHalfDisc) :=
        (PuncturedInversion.contMDiffOn_inv.continuousOn.mono hN0).preimage_isClosed_of_isClosed
          hN TwoPunctures.isCompact_standardHalfDisc.isClosed
      convert hR using 1
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        refine ⟨?_, ?_⟩
        · have hp := PuncturedInversion.sq_add_sq_pos x.2.2
          have h0 : |x.1.val 0| ≤ 3 := x.2.1 0
          have h1 : |x.1.val 1| ≤ 3 := x.2.1 1
          simp only [N, mem_ofPred_eq, Set.domRestrict_apply, PuncturedInversion.inv_val_zero,
            PuncturedInversion.inv_val_one]
          rw [div_pow, div_pow, neg_pow, ← add_div, le_div_iff₀ (by positivity)]
          have ha : x.1.val 0 ^ 2 ≤ 9 := by
            nlinarith [sq_abs (x.1.val 0), abs_nonneg (x.1.val 0)]
          have hb : x.1.val 1 ^ 2 ≤ 9 := by
            nlinarith [sq_abs (x.1.val 1), abs_nonneg (x.1.val 1)]
          nlinarith
        · change PuncturedInversion.inv (PuncturedInversion.inv x.1) ∈ standardHalfDisc
          rw [PuncturedInversion.inv_inv x.2.2]
          exact x.2.1
      · rintro ⟨hyN, hy⟩
        exact ⟨⟨_, hy, PuncturedInversion.inv_ne_zero (hN0 _ hyN)⟩,
          PuncturedInversion.inv_inv (hN0 _ hyN)⟩
  · rw [Manifold.mem_boundary_euclideanHalfSpace_iff, PuncturedInversion.inv_val_zero,
      div_eq_zero_iff, or_iff_left (PuncturedInversion.sq_add_sq_pos hx).ne']

end OneEdge

/-! ### Two punctures on the component: the bigon -/

section Bigon

/-- **The bigon has a boundary diagram with two arcs**, for each of the two states. -/
theorem isBoundaryDiagram_bigon (ε : ℤˣ) :
    (BigonCorners.tangle ε).IsBoundaryDiagram
        (halfPlaneOrientation.restrictOpens puncturedHalfPlane)
        ((𝓡∂ 2).boundary puncturedHalfPlane) ε := by
  have h := isBoundaryDiagram_diagramTangle (f := fun _ => id) (n := 2) two_pos
    BigonCorners.isOrientedCorner_chart BigonCorners.disjoint_chart
    BigonCorners.injective_leavingEdge BigonCorners.leavingEdge_eq
    (fun _ => ⟨contDiff_id, fun x => by simp⟩) (fun _ => by norm_num) ε
  rwa [BigonCorners.iUnion_leavingEdge] at h

/-- **In the bigon the component of a boundary diagram is the whole boundary**: a chart at a
puncture sends the two sides of the puncture to the two edges, so one edge is no component. -/
theorem component_bigon {C : Set puncturedHalfPlane} {ε : ℤˣ}
    {T : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary puncturedHalfPlane) ℤˣ}
    (h : T.IsBoundaryDiagram
        (halfPlaneOrientation.restrictOpens puncturedHalfPlane)
        C ε) : C = (𝓡∂ 2).boundary puncturedHalfPlane := by
  obtain ⟨n, hn, ψ, f, hψ, -, hinj, hcyc, hC, -⟩ := h
  have e : ∀ b : ℝ, (⟨!₂[0, b], by simp⟩ : EuclideanHalfSpace 2) = bd b := fun b =>
    ext_val (by simp [bd]) (by simp [bd])
  have hb : ∀ j, ∀ s : ℝ, s ≠ 0 → ψ j (bd s) ∈ (𝓡∂ 2).boundary puncturedHalfPlane := fun j s hs =>
    ((hψ j).2.2.2 _ (bd_ne_zero hs)).2 (by simp [bd])
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := by
    refine ⟨n - 2, ?_⟩
    by_contra hn2
    obtain rfl : n = 1 := by omega
    have h1 := hcyc 0
    rw [show finRotate 1 0 = (0 : Fin 1) from Subsingleton.elim _ _, leavingEdge, arrivingEdge,
      e, e, connectedComponentIn_eq_iff (hb 0 _ (by norm_num)) (hb 0 _ one_ne_zero)] at h1
    exact not_pos_iff_pos_of_isClosedEmbedding (hψ 0).2.2.1 (hψ 0).2.2.2 h1.symm
  rw [hC]
  refine Subset.antisymm (iUnion_subset fun j => connectedComponentIn_subset _ _) fun x hx => ?_
  by_contra hx'
  have hne : ∀ j, ¬(0 < (ψ j (bd (-1)) : EuclideanHalfSpace 2).val 1 ↔
      0 < (x : EuclideanHalfSpace 2).val 1) := fun j hj => hx' (mem_iUnion.2 ⟨j, by
    rw [leavingEdge, e, (connectedComponentIn_eq_iff (hb j _ (by norm_num)) hx).2 hj]
    exact mem_connectedComponentIn hx⟩)
  have h01 : leavingEdge (𝓡∂ 2) (ψ 0) = leavingEdge (𝓡∂ 2) (ψ 1) := by
    rw [leavingEdge, leavingEdge, e,
      connectedComponentIn_eq_iff (hb 0 _ (by norm_num)) (hb 1 _ (by norm_num))]
    have := hne 0
    have := hne 1
    tauto
  exact absurd (hinj h01) (by simp)

/-- The edge `x₁ < 0` of the bigon alone is no component with a boundary diagram. -/
theorem not_isBoundaryDiagram_one_edge {ε : ℤˣ}
    (T : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary puncturedHalfPlane) ℤˣ) :
    ¬T.IsBoundaryDiagram (halfPlaneOrientation.restrictOpens puncturedHalfPlane)
      (connectedComponentIn ((𝓡∂ 2).boundary puncturedHalfPlane) (curve 0)) ε := by
  intro h
  have h1 : curve 1 ∈ (𝓡∂ 2).boundary puncturedHalfPlane :=
    (PuncturedBoundary.curve_mem_boundary_iff (right_mem_Icc.2 zero_le_one)).2 (Or.inr rfl)
  rw [← component_bigon h] at h1
  exact PuncturedInversion.connectedComponentIn_boundary_ne (connectedComponentIn_eq h1)

/-- **A single corner arc of the bigon is no boundary diagram**, whatever the component. -/
theorem not_isBoundaryDiagram_cornerTangle (μ ν ε : ℤˣ) (C : Set puncturedHalfPlane) :
    ¬(cornerTangle μ ν).IsBoundaryDiagram
        (halfPlaneOrientation.restrictOpens puncturedHalfPlane) C ε := by
  intro h
  obtain rfl := component_bigon h
  obtain ⟨a, b, hab, ha, hb, ⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩, -, -⟩ := two_ends_on_edge h
    ((PuncturedBoundary.curve_mem_boundary_iff (left_mem_Icc.2 zero_le_one)).2 (Or.inl rfl))
  have key : ∀ z ∈ (cornerTangle μ ν).1.2 ε,
      connectedComponentIn ((𝓡∂ 2).boundary puncturedHalfPlane) z.1 =
        connectedComponentIn ((𝓡∂ 2).boundary puncturedHalfPlane) (curve 0) → z.1 = curve 0 := by
    intro z hz hcc
    rw [cornerTangle_ends] at hz
    rcases hz with (hz | ⟨⟨w, hw, rfl⟩, -⟩) | ⟨⟨w, hw, rfl⟩, -⟩
    · exact absurd hz (notMem_empty _)
    · rw [Prod.map_fst, fst_of_mem_cornerStart hw, ← arch_zero_eq_start]
      exact (curve_eq 0).symm
    · rw [Prod.map_fst, fst_of_mem_cornerEnd hw, ← arch_one_eq_stop, ← curve_eq] at hcc
      exact absurd hcc.symm PuncturedInversion.connectedComponentIn_boundary_ne
  exact hab ((key p hp ha).trans (key q hq hb).symm)

/-- The boundary point `(0, -1)` as a standard end point. -/
theorem start_eq_bd : (⟨!₂[0, -1], by simp⟩ : EuclideanHalfSpace 2) = bd (-1) :=
  ext_val (by simp [bd]) (by simp [bd])

/-- The boundary point `(0, 1)` as a standard end point. -/
theorem stop_eq_bd : (⟨!₂[0, 1], by simp⟩ : EuclideanHalfSpace 2) = bd 1 :=
  ext_val (by simp [bd]) (by simp [bd])

/-- **The height order `o⁺` is part of a boundary diagram.** Lift the arc at the origin of the
bigon above the arc at infinity. On the edge with negative second coordinate, whose direction
goes from the origin to infinity, the end that comes first is then the higher one. The two arcs
still form a stated tangle, and it is a boundary diagram for no choice of the charts, of the
heights and of the component: the order of the ends along the boundary is the induced one, not
one that can be chosen. -/
theorem exists_tangle_not_isBoundaryDiagram_reversed (ε : ℤˣ) :
    ∃ T : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary puncturedHalfPlane) ℤˣ,
      T.1.1 = ⋃ j, Prod.map (BigonCorners.chart j) (fun h : ℝ => h + 10 * (j.val : ℝ)) ''
        cornerArc ∧
      T.1.2 = (fun l => {p | l = ε ∧ ∃ j, p ∈ Prod.map (BigonCorners.chart j)
        (fun h : ℝ => h + 10 * (j.val : ℝ)) '' (cornerStart ∪ cornerEnd)}) ∧
      ∀ C : Set puncturedHalfPlane,
        ¬T.IsBoundaryDiagram (halfPlaneOrientation.restrictOpens puncturedHalfPlane) C ε := by
  set f : Fin 2 → ℝ → ℝ := fun j h => h + 10 * (j.val : ℝ) with hf
  have hfc : ∀ j, IsHeightChange (f j) := fun j =>
    ⟨contDiff_id.add contDiff_const, fun x => by simp [f]⟩
  have hcorner := BigonCorners.isOrientedCorner_chart
  have hparam : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary puncturedHalfPlane)
      (fun i : Fin 0 => i.elim0) (diagramBand BigonCorners.chart f) := by
    refine isTangleParam_of_singles (isTangleParam_diagramBand_single hcorner hfc) ?_ ?_
    · intro i j p hp q hq e
      by_contra hij
      exact disjoint_left.1 (BigonCorners.disjoint_chart hij)
        ⟨_, arch_mem_cornerSector hp.1, rfl⟩
        ⟨_, arch_mem_cornerSector hq.1, (congrArg Prod.fst e).symm⟩
    · intro i j hij p hp q hq _ _ _ e
      simp only [diagramBand, Function.comp_apply, verticalBand, Prod.map_snd, f] at e
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one] at e
        linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2, hq.1.1, hq.1.2, hq.2.1, hq.2.2]
      · simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one] at e
        linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2, hq.1.1, hq.1.2, hq.2.1, hq.2.2]
      · exact absurd rfl hij
  refine ⟨diagramTangle hparam ε, diagramTangle_bands hcorner hparam ε,
    bandEnds_diagramBand BigonCorners.chart f ε, fun C h => ?_⟩
  obtain ⟨n, -, ψ, g, hψ, hdisj, hinj, hcyc, -, hg, hord, -, hE⟩ := h
  have hT : bandEnds (diagramBand BigonCorners.chart f) (fun _ _ => ε) =
      fun l => {p | l = ε ∧ ∃ j, p ∈ Prod.map (ψ j) (g j) '' (cornerStart ∪ cornerEnd)} := hE
  rw [bandEnds_diagramBand] at hT
  obtain ⟨-, h2, h3, -⟩ := BigonCorners.chart_val_one
  have hlt : (BigonCorners.chart 0 (bd 1) : EuclideanHalfSpace 2).val 1 <
      (BigonCorners.chart 1 (bd (-1)) : EuclideanHalfSpace 2).val 1 ∧
      (BigonCorners.chart 1 (bd (-1)) : EuclideanHalfSpace 2).val 1 < 0 := by
    rw [← start_eq_bd, ← stop_eq_bd, h2, h3]
    have h1 : Real.arctan 1 ^ 2 < 1 ^ 2 := BigonCorners.sq_arctan_lt_sq one_ne_zero
    have h0 := Real.arctan_pos.2 one_pos
    constructor <;> nlinarith
  have hmem : ∀ (j : Fin 2) (q : EuclideanHalfSpace 2 × ℝ), q ∈ cornerStart ∪ cornerEnd →
      ∃ k, Prod.map (BigonCorners.chart j) (f j) q ∈
        Prod.map (ψ k) (g k) '' (cornerStart ∪ cornerEnd) := by
    intro j q hq
    have h := congrFun hT ε
    have hp : Prod.map (BigonCorners.chart j) (f j) q ∈
        {p | ε = ε ∧ ∃ j, p ∈ Prod.map (BigonCorners.chart j) (f j) ''
          (cornerStart ∪ cornerEnd)} := ⟨rfl, j, mem_image_of_mem _ hq⟩
    rw [h] at hp
    exact hp.2
  have hb : ∀ k, ∀ s : ℝ, s ≠ 0 → ψ k (bd s) ∈ (𝓡∂ 2).boundary puncturedHalfPlane :=
    fun k s hs => ((hψ k).2.2.2 _ (bd_ne_zero hs)).2 (by simp [bd])
  obtain ⟨k, qp, hqp, hp⟩ := hmem 0 (bd 1, 1) (Or.inr ⟨by simp [bd], by simp [bd], by norm_num⟩)
  obtain ⟨l, qq, hqq, hq⟩ :=
    hmem 1 (bd (-1), 0) (Or.inl ⟨by simp [bd], by simp [bd], by norm_num⟩)
  have hp1 : ψ k qp.1 = BigonCorners.chart 0 (bd 1) := congrArg Prod.fst hp
  have hq1 : ψ l qq.1 = BigonCorners.chart 1 (bd (-1)) := congrArg Prod.fst hq
  have hp2 : g k qp.2 = 1 := by
    have := congrArg Prod.snd hp
    simpa [f] using this
  have hq2 : g l qq.2 = 10 := by
    have := congrArg Prod.snd hq
    simpa [f] using this
  have hedge : connectedComponentIn ((𝓡∂ 2).boundary puncturedHalfPlane) (ψ k qp.1) =
      connectedComponentIn ((𝓡∂ 2).boundary puncturedHalfPlane) (ψ l qq.1) := by
    rw [hp1, hq1]
    refine (connectedComponentIn_eq_iff ?_ ?_).2 (iff_of_false ?_ ?_)
    · rw [← stop_eq_bd]
      exact (BigonCorners.chart_mem_boundary 0).2
    · rw [← start_eq_bd]
      exact (BigonCorners.chart_mem_boundary 1).1
    · linarith [hlt.1, hlt.2]
    · linarith [hlt.2]
  have harr : ∀ i, arrivingEdge (𝓡∂ 2) (ψ i) = leavingEdge (𝓡∂ 2) (ψ ((finRotate n).symm i)) :=
    fun i => by rw [hcyc, Equiv.apply_symm_apply]
  rcases hqp with hqp | hqp <;> rcases hqq with hqq | hqq
  · rw [fst_of_mem_cornerStart hqp] at hp1 hedge
    rw [fst_of_mem_cornerStart hqq] at hq1 hedge
    obtain rfl : k = l := hinj hedge
    rw [hp1] at hq1
    exact hlt.1.ne (by rw [hq1])
  · rw [fst_of_mem_cornerStart hqp, start_eq_bd] at hp1
    rw [fst_of_mem_cornerEnd hqq, stop_eq_bd] at hq1
    obtain ⟨t, ht, e⟩ := BigonPunctureDirection.exists_eq_of_lt (hψ k)
      (b := (BigonCorners.chart 1 (bd (-1)) : EuclideanHalfSpace 2).val 1)
      (by rw [hp1]; exact hlt.1) hlt.2
    have e' : ψ k (bd t) = ψ l (bd 1) := by
      rw [e]
      refine Subtype.ext ?_
      rw [coe_incl (bd_ne_zero hlt.2.ne)]
      refine ext_val ?_ ?_
      · rw [(mem_boundary_iff _).1 (hb l 1 one_ne_zero)]
        simp [bd]
      · rw [hq1]
        simp [bd]
    have hts : bd t ∈ cornerSector := ⟨bd_ne_zero ht.2.ne, by
      rw [bd, pt_val_zero, pt_val_one]
      nlinarith [ht.1, ht.2]⟩
    have h1s : bd 1 ∈ cornerSector := ⟨bd_ne_zero one_ne_zero, by simp [bd]⟩
    by_cases hkl : k = l
    · subst hkl
      have := congrArg (fun z : EuclideanHalfSpace 2 => z.val 1) (congrArg Subtype.val
        ((hψ k).2.2.1.injective
          (a₁ := ⟨_, BigonPunctureDirection.bd_mem ht.2.ne
            (by rw [abs_of_neg ht.2]; linarith [ht.1])⟩)
          (a₂ := ⟨_, BigonPunctureDirection.bd_mem one_ne_zero (by norm_num)⟩) e'))
      simp [bd] at this
      linarith [ht.2]
    · exact disjoint_left.1 (hdisj hkl) (mem_image_of_mem _ hts) ⟨_, h1s, e'.symm⟩
  · rw [fst_of_mem_cornerEnd hqp] at hedge
    rw [fst_of_mem_cornerStart hqq] at hedge
    have hk : finRotate n l = k := by
      have h : leavingEdge (𝓡∂ 2) (ψ ((finRotate n).symm k)) = leavingEdge (𝓡∂ 2) (ψ l) :=
        (harr k).symm.trans hedge
      rw [← hinj h, Equiv.apply_symm_apply]
    have h := hord l
    rw [hk] at h
    have hl := (strictMono_of_deriv_pos (hg l).2).monotone
      (show qq.2 ≤ 1 / 4 from (abs_le.1 hqq.2.2).2)
    have hh := (strictMono_of_deriv_pos (hg k).2).monotone
      (show 3 / 4 ≤ qp.2 by linarith [(abs_le.1 hqp.2.2).1])
    linarith
  · rw [fst_of_mem_cornerEnd hqp] at hp1 hedge
    rw [fst_of_mem_cornerEnd hqq] at hq1 hedge
    obtain rfl : k = l := (finRotate n).symm.injective
      (hinj ((harr k).symm.trans (hedge.trans (harr l))))
    rw [hp1] at hq1
    exact hlt.1.ne (by rw [hq1])

variable {R : Type*} [CommRing R] {r : Rˣ}

/-- The bigon has boundary elements, in the stated and in the reduced stated skein algebra. -/
theorem exists_isBoundaryElement_bigon (ε : ℤˣ) :
    StatedSkein.IsBoundaryElement
        (halfPlaneOrientation.restrictOpens puncturedHalfPlane)
        R r ((𝓡∂ 2).boundary puncturedHalfPlane) ε
        (StatedSkein.mk
            (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r (BigonCorners.tangle ε)) ∧
      ReducedStatedSkein.IsBoundaryElement
          (halfPlaneOrientation.restrictOpens puncturedHalfPlane)
          R r ((𝓡∂ 2).boundary puncturedHalfPlane) ε
        (ReducedStatedSkein.ofStatedSkein
            (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
          (StatedSkein.mk
              (halfPlaneOrientation.restrictOpens puncturedHalfPlane)
              R r (BigonCorners.tangle ε))) :=
  ⟨⟨_, isBoundaryDiagram_bigon ε, rfl⟩, ⟨_, isBoundaryDiagram_bigon ε, rfl⟩⟩

/-- **Neither boundary element of the bigon vanishes in the reduced stated skein algebra**, when
`3 = 0` and `r² = -1` in a non-trivial ring. -/
theorem exists_reduced_isBoundaryElement_ne_zero [Nontrivial R] (h3 : (3 : R) = 0)
    (hr : (r : R) ^ 2 = -1) (ε : ℤˣ) :
    ∃ x, ReducedStatedSkein.IsBoundaryElement
        (halfPlaneOrientation.restrictOpens puncturedHalfPlane)
        R r ((𝓡∂ 2).boundary puncturedHalfPlane) ε x ∧
      x ≠ 0 := by
  refine ⟨_, (exists_isBoundaryElement_bigon ε).2, fun h => ?_⟩
  have h1 := edgeWeight_eq_zero_of_mem_badArcIdeal h3 hr
    ((ReducedStatedSanity.ofStatedSkein_eq_zero_iff _ _ _ _).1 h)
  rw [BigonCorners.edgeWeight_tangle h3 hr] at h1
  exact one_ne_zero h1

/-- **The boundary elements `[D_∂, s⁺]` and `[D_∂, s⁻]` of the bigon are different**, the sums of
the states over the boundary being `4` and `-4`. -/
theorem exists_isBoundaryElement_plus_ne_minus [Nontrivial R] (h3 : (3 : R) = 0)
    (hr : (r : R) ^ 2 = -1) :
    ∃ x y, StatedSkein.IsBoundaryElement
        (halfPlaneOrientation.restrictOpens puncturedHalfPlane)
        R r ((𝓡∂ 2).boundary puncturedHalfPlane) 1 x ∧
      StatedSkein.IsBoundaryElement
          (halfPlaneOrientation.restrictOpens puncturedHalfPlane)
          R r ((𝓡∂ 2).boundary puncturedHalfPlane) (-1) y ∧
      x ≠ y := by
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  refine ⟨_, _, (exists_isBoundaryElement_bigon 1).1, (exists_isBoundaryElement_bigon (-1)).1,
    fun he => ?_⟩
  have h := congrArg (StatedSkein.stateSumProj
      (halfPlaneOrientation.restrictOpens puncturedHalfPlane)
      R r ((𝓡∂ 2).boundary puncturedHalfPlane)
    (fun x _ _ => connectedComponentIn_subset _ _) 4) he
  rw [StatedSkein.stateSumProj_mk, StatedSkein.stateSumProj_mk, BigonCorners.stateSum_tangle,
    BigonCorners.stateSum_tangle, if_pos (by norm_num), if_neg (by norm_num)] at h
  have h1 := BigonCorners.edgeWeight_tangle h3 hr (1 : ℤˣ)
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- One edge of the bigon has no boundary element, in either algebra. -/
theorem not_isBoundaryElement_one_edge (ε : ℤˣ)
    (x : StatedSkein (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r)
    (y : ReducedStatedSkein (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r) :
    ¬StatedSkein.IsBoundaryElement (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
        (connectedComponentIn ((𝓡∂ 2).boundary puncturedHalfPlane) (curve 0)) ε x ∧
      ¬ReducedStatedSkein.IsBoundaryElement
        (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
        (connectedComponentIn ((𝓡∂ 2).boundary puncturedHalfPlane) (curve 0)) ε y :=
  ⟨fun ⟨T, hT, _⟩ => not_isBoundaryDiagram_one_edge T hT,
    fun ⟨T, hT, _⟩ => not_isBoundaryDiagram_one_edge T hT⟩

/-- **The boundary element of the bigon for one state is no boundary element for the other
state**, whatever the component, in the stated or in the reduced algebra: the state sums over the
boundary have opposite signs. -/
theorem not_isBoundaryElement_opposite [Nontrivial R] (h3 : (3 : R) = 0)
    (hr : (r : R) ^ 2 = -1) (C : Set puncturedHalfPlane) (ε : ℤˣ) :
    ¬StatedSkein.IsBoundaryElement (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
        C ε (StatedSkein.mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
          (BigonCorners.tangle (-ε))) ∧
      ¬ReducedStatedSkein.IsBoundaryElement
        (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r C ε
        (ReducedStatedSkein.ofStatedSkein
          (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
          (StatedSkein.mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
            (BigonCorners.tangle (-ε)))) := by
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have key : ∀ T : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary puncturedHalfPlane) ℤˣ,
      T.IsBoundaryDiagram (halfPlaneOrientation.restrictOpens puncturedHalfPlane) C ε →
      (StatedSkein.mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
          (BigonCorners.tangle (-ε)) -
        StatedSkein.mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r T) ∉
        StatedSkein.badArcIdeal (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r := by
    intro T hT hmem
    let k : ℤ := 4 * ((-ε : ℤˣ) : ℤ)
    let W := (edgeWeight (-1) h3 hr).comp (StatedSkein.stateSumProj
      (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
      ((𝓡∂ 2).boundary puncturedHalfPlane) (fun x _ _ => connectedComponentIn_subset _ _) k)
    have hW := StatedSkein.eq_zero_of_mem_badArcIdeal _ r W (fun T₁ A T₂ hA => ?_) hmem
    · have hne : T.stateSum ((𝓡∂ 2).boundary puncturedHalfPlane) ≠ k := by
        intro e
        have h := stateSum_mul_pos hT
        rw [e] at h
        rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num [k] at h
      simp only [W, LinearMap.comp_apply, map_sub, StatedSkein.stateSumProj_mk,
        BigonCorners.stateSum_tangle, k, if_true, if_neg hne, map_zero, sub_zero,
        BigonCorners.edgeWeight_tangle h3 hr] at hW
      exact one_ne_zero hW
    · simp only [W, LinearMap.comp_apply, StatedSkein.stateSumProj_mk]
      split_ifs
      · rw [edgeWeight, StatedSkein.gaugedEndWeightFunctional_mk]
        have hA' : A.IsCornerArc (halfPlaneOrientation.restrictOpens puncturedHalfPlane)
            (-1) (-(-1)) := by rwa [neg_neg]
        exact gaugedEndWeight_stack_cornerArc _ _ hA' T₁ T₂
      · exact map_zero _
  refine ⟨fun ⟨T, hT, he⟩ => key T hT ?_, fun ⟨T, hT, he⟩ => key T hT ?_⟩
  · rw [he, sub_self]
    exact zero_mem _
  · exact (ReducedStatedSanity.ofStatedSkein_eq_iff _ _ _ _ _).1 he

/-- A coefficient ring for the preceding tests: the field with nine elements. -/
theorem exists_coefficients :
    ∃ (R : Type) (_ : CommRing R) (_ : Nontrivial R) (r : Rˣ),
      (3 : R) = 0 ∧ (r : R) ^ 2 = -1 :=
  ⟨F9, inferInstance, inferInstance, F9.i, F9.three_eq_zero, F9.i_sq⟩

end Bigon

/-! ### The strip -/

section Strip

open Bigon QuantumGroup

variable {R : Type*} [CommRing R] {r : Rˣ}

/-- **The boundary elements of the bigon in `O_{q²}(SL(2))`**, for `q = r²`.  The stated skein
algebra of the strip `[0, 1] × ℝ` is generated by its arcs `a`, `b`, `c`, `d`.  The boundary diagram
with the state `+` at every end has the class `q a²`, the one with the state `-` the class `q d²`.
Turned upside down, so that the ends on each edge have the opposite order `o⁻` of heights, it has
the class `q⁻¹ a²` or `q⁻¹ d²`. -/
theorem exists_isBoundaryDiagram_strip (ε : ℤˣ) :
    ∃ T : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) ℤˣ,
      T.IsBoundaryDiagram orientation
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) ε ∧
      StatedSkein.mk orientation R r T = ((r ^ 2 : Rˣ) : R) • arcs R r ![ε] ![ε] ^ 2 ∧
      StatedSkein.mk orientation R r T.reflect =
        (((r ^ 2)⁻¹ : Rˣ) : R) • arcs R r ![ε] ![ε] ^ 2 := by
  obtain ⟨s, rfl⟩ : ∃ s : Rˣ, r = s⁻¹ := ⟨r⁻¹, (inv_inv r).symm⟩
  obtain ⟨T, hT, hiso⟩ := BigonBoundary.exists_isBoundaryDiagram ε
  have key : ∀ u : Rˣ, StatedSkein.mk orientation R u T =
      ((u ^ 2 : Rˣ) : R) • arcs R u ![ε] ![ε] ^ 2 := fun u => by
    rw [StatedSkein.mk_eq_of_isotopic hiso, pow_two (arcs R u ![ε] ![ε]), ← BigonTest.arcs_pair,
      BigonTest.arcs_pair_eq_smul, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      one_smul]
  refine ⟨T, hT, key _, ?_⟩
  obtain ⟨F, hF, -, hmul⟩ := StatedSkein.exists_reflectEquiv orientation R s
  have harc : F (arcs R s ![ε] ![ε]) = arcs R s⁻¹ ![ε] ![ε] := by
    refine (hF _).trans (congrArg _ (Subtype.ext (Prod.ext (Set.ext fun q => ?_)
      (funext fun l => Set.ext fun q => ?_))))
    · rw [StatedTangle.reflect_fst, mem_image_iff_of_inverse heightMirror_heightMirror
        heightMirror_heightMirror, BigonTest.mem_arcs_one_bands, BigonTest.mem_arcs_one_bands,
        heightMirror_apply, abs_neg]
    · rw [StatedTangle.reflect_snd, mem_image_iff_of_inverse heightMirror_heightMirror
        heightMirror_heightMirror, BigonTest.mem_arcs_one_ends, BigonTest.mem_arcs_one_ends,
        heightMirror_apply, abs_neg]
  rw [← hF, key, map_smul, pow_two (arcs R s ![ε] ![ε]), hmul, harc, ← pow_two (arcs R s⁻¹ _ _),
    inv_pow, inv_inv]

/-- **The boundary elements of the bigon in the reduced stated skein algebra** are central, and
their product is `q²`, so both are invertible. -/
theorem boundaryElement_strip_central :
    let x := fun ε : ℤˣ => ReducedStatedSkein.ofStatedSkein orientation R r
      (((r ^ 2 : Rˣ) : R) • arcs R r ![ε] ![ε] ^ 2)
    (∀ ε, ReducedStatedSkein.IsBoundaryElement orientation R r
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) ε (x ε)) ∧
      x 1 * x (-1) = ((r ^ 4 : Rˣ) : R) • 1 ∧ ∀ ε z, x ε * z = z * x ε := by
  intro x
  let π := ReducedStatedSkein.ofStatedSkein orientation R r
  obtain ⟨φ, ha, hb, hc, hd⟩ := exists_algEquiv_oqSL2 R r
  have h0 : ∀ η : ℤˣ, π (arcs R r ![η] ![-η]) = 0 := fun η =>
    (ReducedStatedSanity.ofStatedSkein_eq_zero_iff _ _ _ _).2 (arcs_single_mem_badArcIdeal R r η)
  let ψ : OqSL2 R (r ^ 4) →ₐ[R] ReducedStatedSkein orientation R r := π.comp φ.symm.toAlgHom
  have hψ : ∀ y, ψ (φ y) = π y := fun y => congrArg π (φ.symm_apply_apply y)
  have hψb : ψ OqSL2.b = 0 := by rw [← hb, hψ]; exact h0 1
  have hψc : ψ OqSL2.c = 0 := by rw [← hc, hψ]; simpa using h0 (-1)
  have had : ψ OqSL2.a * ψ OqSL2.d = 1 := by
    rw [← map_mul, OqSL2.a_mul_d, Units.smul_def, map_add, map_one, map_smul, map_mul, hψb,
      mul_zero, smul_zero, add_zero]
  have hda : ψ OqSL2.d * ψ OqSL2.a = 1 := by
    rw [← map_mul, OqSL2.d_mul_a, Units.smul_def, map_add, map_one, map_smul, map_mul, hψb,
      mul_zero, smul_zero, add_zero]
  have hx1 : x 1 = ((r ^ 2 : Rˣ) : R) • ψ OqSL2.a ^ 2 := by
    rw [← ha, hψ, ← map_pow, ← map_smul]
  have hx2 : x (-1) = ((r ^ 2 : Rˣ) : R) • ψ OqSL2.d ^ 2 := by
    rw [← hd, hψ, ← map_pow, ← map_smul]
  have hz : ∀ u, Commute u (ψ OqSL2.a) → Commute u (ψ OqSL2.d) → ∀ z, Commute u z := by
    intro u hua hud z
    obtain ⟨y, rfl⟩ := ReducedStatedSanity.ofStatedSkein_surjective _ R r z
    rw [show ReducedStatedSkein.ofStatedSkein orientation R r y = ψ (φ y) from (hψ y).symm]
    induction φ y using OqSL2.induction_on with
    | algebraMap c => rw [AlgHom.commutes]; exact (Algebra.commutes c u).symm
    | a => exact hua
    | b => rw [hψb]; exact Commute.zero_right u
    | c => rw [hψc]; exact Commute.zero_right u
    | d => exact hud
    | add v w hv hw => rw [map_add]; exact hv.add_right hw
    | mul v w hv hw => rw [map_mul]; exact hv.mul_right hw
  have hcomm : Commute (ψ OqSL2.a) (ψ OqSL2.d) := had.trans hda.symm
  refine ⟨fun ε => ?_, ?_, fun ε => ?_⟩
  · obtain ⟨T, hT, h, -⟩ := exists_isBoundaryDiagram_strip (R := R) (r := r) ε
    exact ⟨T, hT, congrArg π h.symm⟩
  · rw [hx1, hx2, smul_mul_smul_comm, ← hcomm.mul_pow, had, one_pow, ← Units.val_mul, ← pow_add]
  · rcases Int.units_eq_one_or ε with rfl | rfl
    · rw [hx1]
      exact hz _ (((Commute.refl _).pow_left 2).smul_left _) ((hcomm.pow_left 2).smul_left _)
    · rw [hx2]
      exact hz _ ((hcomm.symm.pow_left 2).smul_left _)
        (((Commute.refl _).pow_left 2).smul_left _)

/-- **The order `o⁺` cannot be replaced by the opposite one**: for `q² ≠ 1` a boundary diagram of the
bigon and its mirror image, in which the ends on each edge have the opposite order of heights,
have different classes in the reduced stated skein algebra. -/
theorem exists_isBoundaryDiagram_ne_reflect (hr : (r : R) ^ 4 ≠ 1) (ε : ℤˣ) :
    ∃ T : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) ℤˣ,
      T.IsBoundaryDiagram orientation
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) ε ∧
      ReducedStatedSkein.ofStatedSkein orientation R r (StatedSkein.mk orientation R r T) ≠
        ReducedStatedSkein.ofStatedSkein orientation R r
          (StatedSkein.mk orientation R r T.reflect) := by
  obtain ⟨T, hT, h1, h2⟩ := exists_isBoundaryDiagram_strip (R := R) (r := r) ε
  obtain ⟨φ, ha, hb, hc, hd⟩ := exists_algEquiv_oqSL2 R r
  let χ : StatedSkein orientation R r →ₐ[R] R := (OqSL2.lift (r ^ 4) (1 : R) 0 0 1 (by simp)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).comp φ.toAlgHom
  have hχ : ∀ s t : ℤˣ, χ (arcs R r ![s] ![t]) = if s = t then 1 else 0 := by
    intro s t
    change OqSL2.lift _ _ _ _ _ _ _ _ _ _ _ _ (φ _) = _
    rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl
    · rw [ha, OqSL2.lift_a, if_pos rfl]
    · rw [hb, OqSL2.lift_b, if_neg (by decide)]
    · rw [hc, OqSL2.lift_c, if_neg (by decide)]
    · rw [hd, OqSL2.lift_d, if_pos rfl]
  obtain ⟨χ', hχ', -⟩ := ReducedStatedSanity.existsUnique_lift orientation R r χ fun T hT =>
    map_mk_eq_zero_of_isBadArc R r χ (fun η => (hχ _ _).trans (if_neg (units_ne_neg_self η))) hT
  refine ⟨T, hT, fun h => hr ?_⟩
  have h' := congrArg χ' h
  rw [hχ', hχ', h1, h2, map_smul, map_smul, map_pow, hχ, if_pos rfl, one_pow, smul_eq_mul, mul_one,
    smul_eq_mul, mul_one] at h'
  have hu : r ^ 2 * r ^ 2 = 1 := mul_eq_one_iff_eq_inv.2 (Units.ext h')
  rw [← pow_add] at hu
  simpa using congrArg Units.val hu

end Strip

end Skein.BoundaryElementSanity
