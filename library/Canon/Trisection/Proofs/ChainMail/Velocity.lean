/-
The velocities of curves in the coordinates of a triangulation.
-/
import Canon.Lemmas.Triangulation.Linearisation
import Canon.Trisection.Proofs.ChainMail.Ranking

/-!
# The velocities of curves in the coordinates of a triangulation

A triangulation of class `C¹` of a 4-manifold is on each closed 4-simplex an embedding of class
`C¹`, so a curve with a velocity has in the coordinates a velocity along each 4-simplex in which
it runs, linear in the velocity.  Read in one chart this linear map depends continuously on the
point, and on the directions of the carrier of a point it is the same for all simplices there.

## Main definitions

* `HandleCalculus.ChainMail.coord`: the coordinates of a point;
* `HandleCalculus.ChainMail.IsTop`: a simplex of five vertices;
* `HandleCalculus.ChainMail.IsVelocity`: the linear maps of the velocities.

## Main results

* `HandleCalculus.ChainMail.exists_isVelocity`.
-/

open Set Filter Function Topology Module AbstractSimplicialComplex Asymptotics
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.ChainMail

/-- The model of four-space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {M : Type} [TopologicalSpace M]

/-- The barycentric coordinates of a point. -/
def coord (T : TriangulationB M) (y : M) : Fin T.numVertices → ℝ := (T.toHomeomorph.symm y).1

/-- The coordinates are continuous. -/
theorem continuous_coord (T : TriangulationB M) : Continuous (coord T) :=
  continuous_subtype_val.comp T.toHomeomorph.symm.continuous

/-- The coordinates of a point lie in the standard simplex. -/
theorem coord_mem_stdSimplex (T : TriangulationB M) (y : M) :
    coord T y ∈ stdSimplex ℝ (Fin T.numVertices) := by
  obtain ⟨s, -, hs⟩ := mem_iUnion₂.1 (T.toHomeomorph.symm y).2
  exact hs.1

/-- The simplex `j` of the triangulation has five vertices. -/
def IsTop (T : TriangulationB M) (j : Finset (Fin T.numVertices)) : Prop :=
  j ∈ T.complex.faces ∧ j.card = 5

variable [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]

/-- The maps `W j y` give the velocities in the coordinates of the curves that run in the top
simplex `j` from the velocities at `y`; near a point they are continuous in the chart there and
approximate the coordinates to first order, and they agree on the directions of the carrier. -/
structure IsVelocity (T : TriangulationB M)
    (W : Finset (Fin T.numVertices) → M → E4 →L[ℝ] (Fin T.numVertices → ℝ)) : Prop where
  /-- The velocity of a curve that runs in a simplex. -/
  slope : ∀ j, IsTop T j → ∀ (γ : ℝ → M) (s : ℝ) (V : E4),
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 4) γ s (ContinuousLinearMap.toSpanSingleton ℝ V) →
    coord T (γ s) ∈ closedFace j → ∀ L ≤ 𝓝[≠] s,
      (∀ᶠ t in L, coord T (γ t) ∈ closedFace j) →
      Tendsto (fun t => (t - s)⁻¹ • (coord T (γ t) - coord T (γ s))) L (𝓝 (W j (γ s) V))
  /-- Near a point the maps are continuous in a chart and approximate the differences of the
  coordinates strictly. -/
  chart : ∀ y₀ j, IsTop T j → coord T y₀ ∈ closedFace j →
    ∃ A : M → E4 →L[ℝ] (Fin T.numVertices → ℝ),
      ContinuousWithinAt A {y | coord T y ∈ closedFace j} y₀ ∧
      (∀ᶠ y in 𝓝[{y | coord T y ∈ closedFace j}] y₀, ∀ V : E4,
        W j y V = A y (mfderiv (𝓡 4) 𝓘(ℝ, E4) (extChartAt (𝓡 4) y₀) y V)) ∧
      ∀ η > (0 : ℝ), ∃ U ∈ 𝓝 y₀, ∀ y ∈ U, ∀ y' ∈ U, coord T y ∈ closedFace j →
        coord T y' ∈ closedFace j → ‖coord T y - coord T y' -
          A y₀ (extChartAt (𝓡 4) y₀ y - extChartAt (𝓡 4) y₀ y')‖ ≤
            η * ‖extChartAt (𝓡 4) y₀ y - extChartAt (𝓡 4) y₀ y'‖
  /-- The directions of the carrier are velocities of single vectors. -/
  carrier : ∀ y (d : Fin T.numVertices → ℝ), (∀ i, coord T y i = 0 → d i = 0) → ∑ i, d i = 0 →
    ∃ V : E4, ∀ j, IsTop T j → coord T y ∈ closedFace j → W j y V = d
  /-- At a point of a simplex of five vertices the velocities are all directions of the simplex,
  each of one vector. -/
  bijective : ∀ y j, IsTop T j → coord T y ∈ closedFace j → Injective (W j y) ∧
    (∀ V, (∀ i, i ∉ j → W j y V i = 0) ∧ ∑ i, W j y V i = 0) ∧
    ∀ d : Fin T.numVertices → ℝ, (∀ i, i ∉ j → d i = 0) → ∑ i, d i = 0 → ∃ V, W j y V = d

variable {T : TriangulationB M}

/-- A closed simplex of five vertices parametrised by four of its coordinates. -/
theorem exists_topReading (hT : T.IsOfClass (𝓡 4) 1) {j : Finset (Fin T.numVertices)}
    (hj : IsTop T j) :
    ∃ (d : ℕ) (ι : (Fin d → ℝ) →L[ℝ] (Fin T.numVertices → ℝ))
      (π : (Fin T.numVertices → ℝ) →L[ℝ] (Fin d → ℝ)) (a₀ : Fin T.numVertices → ℝ)
      (S : Set (Fin d → ℝ)) (F : (Fin d → ℝ) → M),
      d = 4 ∧ Convex ℝ S ∧ (interior S).Nonempty ∧
      (∀ a ∈ closedFace j, π (a - a₀) ∈ S ∧ a₀ + ι (π (a - a₀)) = a) ∧
      (∀ c ∈ S, a₀ + ι c ∈ closedFace j) ∧ (∀ c, π (ι c) = c) ∧
      (∀ c, (∀ i, i ∉ j → ι c i = 0) ∧ ∑ i, ι c i = 0) ∧
      (∀ v : Fin T.numVertices → ℝ, (∀ i, i ∉ j → v i = 0) → ∑ i, v i = 0 → ι (π v) = v) ∧
      (∀ y, coord T y ∈ closedFace j → F (π (coord T y - a₀)) = y) ∧
      ContMDiffOn 𝓘(ℝ, Fin d → ℝ) (𝓡 4) 1 F S ∧
      (∀ c ∈ S, coord T (F c) = a₀ + ι c) ∧
      ∀ c ∈ S, (mfderivWithin 𝓘(ℝ, Fin d → ℝ) (𝓡 4) F S c).IsInvertible := by
  classical
  obtain ⟨b, hb⟩ : j.Nonempty := Finset.card_pos.1 (by rw [hj.2]; norm_num)
  obtain ⟨P, hPin, hPs, hPv⟩ := TriangulationB.exists_edgeParametrisation hb
  obtain ⟨g, hg, hgs, hginj⟩ := hT.2 j hj.1
  have hd : Fintype.card (j.erase b) = 4 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem hb, hj.2]
  set e : Fin (Fintype.card (j.erase b)) ≃ (j.erase b) := (Fintype.equivFin _).symm
  set σ : (Fin (Fintype.card (j.erase b)) → ℝ) →L[ℝ] (j.erase b → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (e.symm i)
  set ι := P.comp σ
  set π : (Fin T.numVertices → ℝ) →L[ℝ] (Fin (Fintype.card (j.erase b)) → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (e i : Fin T.numVertices)
  set a₀ : Fin T.numVertices → ℝ := Pi.single b 1
  have ha₀ : a₀ ∈ closedFace j :=
    ⟨single_mem_stdSimplex ℝ b, fun i hi => Pi.single_eq_of_ne (fun h : i = b => hi (h ▸ hb)) _⟩
  set S := (fun c => a₀ + ι c) ⁻¹' closedFace j
  have hπι : ∀ c, π (ι c) = c := fun c => funext fun i => by
    show P (σ c) (e i : Fin T.numVertices) = c i
    rw [hPin]
    exact congrArg c (e.symm_apply_apply i)
  have hιπ : ∀ v : Fin T.numVertices → ℝ, (∀ i, i ∉ j → v i = 0) → ∑ i, v i = 0 → ι (π v) = v :=
    fun v h0 hs => by
      refine Eq.trans (congrArg P (funext fun i => ?_)) (hPv v h0 hs)
      exact congrArg (fun k : j.erase b => v k) (e.apply_symm_apply i)
  have hπ : ∀ a ∈ closedFace j, π (a - a₀) ∈ S ∧ a₀ + ι (π (a - a₀)) = a := fun a ha => by
    have h := hιπ (a - a₀) (fun i hi => by simp [ha.2 i hi, ha₀.2 i hi])
      (by simp [Finset.sum_sub_distrib, ha.1.2, ha₀.1.2])
    have he : a₀ + ι (π (a - a₀)) = a := by rw [h, add_sub_cancel]
    exact ⟨by show a₀ + _ ∈ closedFace j; rw [he]; exact ha, he⟩
  have hSc : Convex ℝ S := ((convex_closedFace j).translate_preimage_right a₀).linear_preimage
    ι.toLinearMap
  have hint : (interior S).Nonempty := by
    set U := {c : Fin (Fintype.card (j.erase b)) → ℝ | (∀ i, 0 < c i) ∧ ∑ i, c i < 1}
    have hU : IsOpen U := by
      simp only [U, ofPred_and, ofPred_forall]
      exact (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)).inter
        (isOpen_lt (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
    have hUS : U ⊆ S := fun c hc => by
      refine TriangulationB.add_mem_closedFace ha₀ (hPs (σ c)).1 (hPs (σ c)).2 fun i hi => ?_
      rcases eq_or_ne i b with rfl | hib
      · have hsum : ∑ k, ι c k = 0 := (hPs (σ c)).2
        have hsub := Finset.sum_subset (f := ι c) (Finset.subset_univ j) fun k _ hk =>
          (hPs (σ c)).1 k hk
        rw [← hsub, ← Finset.add_sum_erase j _ hi, ← Finset.sum_coe_sort] at hsum
        have : ∑ k : j.erase i, ι c k = ∑ k, c k := by
          rw [← e.sum_comp]
          exact Finset.sum_congr rfl fun k _ => congrFun (hπι c) k
        show 0 ≤ a₀ i + ι c i
        simp only [a₀, Pi.single_eq_same]
        linarith [hc.2]
      · have hk : i ∈ j.erase b := Finset.mem_erase.2 ⟨hib, hi⟩
        show 0 ≤ a₀ i + ι c i
        rw [show ι c i = σ c ⟨i, hk⟩ from hPin (σ c) ⟨i, hk⟩]
        simpa [a₀, σ, Pi.single_eq_of_ne hib] using (hc.1 (e.symm ⟨i, hk⟩)).le
    exact ⟨fun _ => 1 / 5, interior_maximal hUS hU
      ⟨fun _ => by norm_num, by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hd]; norm_num⟩⟩
  set F := g ∘ fun c => a₀ + ι c
  have hFc : ∀ c ∈ S, coord T (F c) = a₀ + ι c := fun c hc => by
    have := hg ⟨a₀ + ι c, mem_iUnion₂.2 ⟨j, hj.1, hc⟩⟩ hc
    show (T.toHomeomorph.symm (g (a₀ + ι c))).1 = _
    rw [this, Homeomorph.symm_apply_apply]
  have hFy : ∀ y, coord T y ∈ closedFace j → F (π (coord T y - a₀)) = y := fun y hy => by
    show g (a₀ + ι (π (coord T y - a₀))) = y
    rw [(hπ _ hy).2]
    exact (hg (T.toHomeomorph.symm y) hy).trans (T.toHomeomorph.apply_symm_apply y)
  have hFs : ContMDiffOn 𝓘(ℝ, Fin (Fintype.card (j.erase b)) → ℝ) (𝓡 4) 1 F S :=
    hgs.comp (contDiff_const.add ι.contDiff).contMDiff.contMDiffOn fun c hc => hc
  refine ⟨_, ι, π, a₀, S, F, hd, hSc, hint, hπ, fun c hc => hc, hπι, fun c => hPs (σ c), hιπ,
    hFy, hFs, hFc,
    fun c hc => ?_⟩
  -- the differentials are injective
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, Fin (Fintype.card (j.erase b)) → ℝ) S c :=
    (uniqueDiffOn_convex hSc hint c hc).uniqueMDiffWithinAt
  have hg' := ((hgs _ hc).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt
  have hP : HasMFDerivWithinAt 𝓘(ℝ, Fin (Fintype.card (j.erase b)) → ℝ)
      𝓘(ℝ, Fin T.numVertices → ℝ) (fun c => a₀ + ι c) S c ι :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.2 (ι.hasFDerivAt.const_add a₀).hasFDerivWithinAt
  have hD := ((hFs c hc).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt
  have he := hu.eq hD (hg'.comp c hP fun c hc => hc)
  have hinj : Injective (mfderivWithin 𝓘(ℝ, Fin (Fintype.card (j.erase b)) → ℝ) (𝓡 4) F S c) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    rw [he] at hv
    have := hginj _ hc _ hg' (ι v) (hPs (σ v)).1 (hPs (σ v)).2 hv
    exact (hπι v).symm.trans ((congrArg π this).trans (map_zero π))
  let D : (Fin (Fintype.card (j.erase b)) → ℝ) →L[ℝ] E4 :=
    mfderivWithin 𝓘(ℝ, Fin (Fintype.card (j.erase b)) → ℝ) (𝓡 4) F S c
  have hbij : Bijective D.toLinearMap :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [Module.finrank_fin_fun, hd, finrank_euclideanSpace_fin])).1 hinj⟩
  exact ⟨(LinearEquiv.ofBijective D.toLinearMap hbij).toContinuousLinearEquiv, rfl⟩

/-- **Velocities.** A triangulation of class `C¹` has the linear maps of the velocities. -/
theorem exists_isVelocity (hT : T.IsOfClass (𝓡 4) 1) :
    ∃ W : Finset (Fin T.numVertices) → M → E4 →L[ℝ] (Fin T.numVertices → ℝ),
      IsVelocity T W := by
  classical
  choose d ι π a₀ S F hd hSc hSi hπ hι hπι hιs hιπ hFy hFs hFc hDinv using
    fun j : {j // IsTop T j} => exists_topReading hT j.2
  set c : ∀ j : {j // IsTop T j}, M → Fin (d j) → ℝ := fun j y => π j (coord T y - a₀ j)
  have hcc : ∀ j, Continuous (c j) := fun j =>
    (π j).continuous.comp ((continuous_coord T).sub continuous_const)
  have hcS : ∀ j y, coord T y ∈ closedFace j.1 → c j y ∈ S j := fun j y hy => (hπ j _ hy).1
  have hdiff : ∀ j y y', coord T y ∈ closedFace j.1 → coord T y' ∈ closedFace j.1 →
      coord T y - coord T y' = ι j (c j y - c j y') := fun j y y' hy hy' => by
    conv_lhs => rw [← (hπ j _ hy).2, ← (hπ j _ hy').2, add_sub_add_left_eq_sub]
    simp only [c, map_sub]
  set D : ∀ j : {j // IsTop T j}, (Fin (d j) → ℝ) → ((Fin (d j) → ℝ) →L[ℝ] E4) :=
    fun j p => mfderivWithin 𝓘(ℝ, Fin (d j) → ℝ) (𝓡 4) (F j) (S j) p
  have hDi : ∀ j, ∀ p ∈ S j, (D j p).IsInvertible := hDinv
  refine ⟨fun j y => if h : IsTop T j then (ι ⟨j, h⟩).comp (D ⟨j, h⟩ (c ⟨j, h⟩ y)).inverse else 0,
    ?_⟩
  -- a simplex read in a chart
  have hread : ∀ (j : {j // IsTop T j}) y₀ y, coord T y ∈ closedFace j.1 →
      y ∈ (chartAt E4 y₀).source →
      HasFDerivWithinAt (extChartAt (𝓡 4) y₀ ∘ F j)
        ((mfderiv (𝓡 4) 𝓘(ℝ, E4) (extChartAt (𝓡 4) y₀) y).comp (D j (c j y))) (S j) (c j y) := by
    intro j y₀ y hy hsrc
    refine hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 ?_
    refine HasMFDerivAt.comp_hasMFDerivWithinAt (x := c j y) ?_
      ((hFs j _ (hcS j y hy)).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt
    rw [hFy j y hy]
    exact (mdifferentiableAt_extChartAt hsrc).hasMFDerivAt
  refine ⟨fun j hj γ s V hγ hs L hL hev => ?_, fun y₀ j hj hy₀ => ?_, fun y v hv hsum => ?_,
    fun y j hj hy => ?_⟩
  · -- curves
    simp only [dif_pos hj]
    set J : {j // IsTop T j} := ⟨j, hj⟩
    set φ := extChartAt (𝓡 4) (γ s)
    have hφd := hread J (γ s) (γ s) hs (mem_chart_source _ _)
    set B : E4 →L[ℝ] E4 := mfderiv (𝓡 4) 𝓘(ℝ, E4) φ (γ s) with hB
    have hBi : B.IsInvertible := isInvertible_mfderiv_extChartAt (mem_extChartAt_source _)
    set A : (Fin (d J) → ℝ) →L[ℝ] E4 := B.comp (D J (c J (γ s)))
    have hAi : A.IsInvertible := hBi.comp (hDi J _ (hcS J _ hs))
    have hγc : ContinuousAt γ s := hγ.continuousAt
    have hder : HasDerivAt (φ ∘ γ) (B V) s := by
      have h1 : HasFDerivAt (φ ∘ γ) (B.comp (ContinuousLinearMap.toSpanSingleton ℝ V)) s :=
        hasMFDerivAt_iff_hasFDerivAt.1
          ((mdifferentiableAt_extChartAt (mem_chart_source _ (γ s))).hasMFDerivAt.comp s hγ)
      have h2 := h1.hasDerivAt
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        one_smul] at h2
      exact h2
    have hL0 : L ≤ 𝓝 s := hL.trans nhdsWithin_le_nhds
    have hlim : Tendsto (fun t => c J (γ t)) L (𝓝[S J] (c J (γ s))) :=
      tendsto_nhdsWithin_iff.2 ⟨(((hcc J).continuousAt.comp hγc).tendsto).mono_left hL0,
        hev.mono fun t ht => hcS J _ ht⟩
    have hφd' : HasFDerivWithinAt (φ ∘ F J) A (S J) (c J (γ s)) := hφd
    have hr := (hφd'.isLittleO).comp_tendsto hlim
    obtain ⟨eA, heA⟩ := hAi
    set δ := fun t => c J (γ t) - c J (γ s)
    set r := fun t => φ (γ t) - φ (γ s) - A (δ t)
    have hr' : r =o[L] δ := hr.congr' (hev.mono fun t ht => by
      show φ (F J (c J (γ t))) - φ (F J (c J (γ s))) - A (δ t) = _
      rw [show F J (c J (γ t)) = γ t from hFy J _ ht, show F J (c J (γ s)) = γ s from hFy J _ hs])
      EventuallyEq.rfl
    have hsl : Tendsto (fun t => (t - s)⁻¹ • (φ (γ t) - φ (γ s))) L (𝓝 (B V)) := by
      have := (hasDerivAt_iff_tendsto_slope.1 hder).mono_left hL
      exact this.congr fun t => by simp [slope, vsub_eq_sub]
    have hOt : (fun t => φ (γ t) - φ (γ s)) =O[L] fun t => t - s :=
      hder.isBigO_sub.mono hL0
    have hδO : δ =O[L] fun t => t - s := by
      have h1 : (fun t => A (δ t)) =O[L] fun t => φ (γ t) - φ (γ s) := by
        have h2 : (fun t => A (δ t)) =O[L] δ := A.isBigO_comp δ L
        have h3 : δ =O[L] fun t => A (δ t) := by
          have := (eA.symm : E4 →L[ℝ] (Fin (d J) → ℝ)).isBigO_comp (fun t => A (δ t)) L
          refine this.congr_left fun t => ?_
          rw [← heA]; simp
        have h4 : r =o[L] fun t => A (δ t) := hr'.trans_isBigO h3
        have h5 := h4.right_isBigO_add
        refine h5.congr_right fun t => ?_
        simp [r]
      have h3 : δ =O[L] fun t => A (δ t) := by
        have := (eA.symm : E4 →L[ℝ] (Fin (d J) → ℝ)).isBigO_comp (fun t => A (δ t)) L
        refine this.congr_left fun t => ?_
        rw [← heA]; simp
      exact (h3.trans h1).trans hOt
    have hrt : Tendsto (fun t => (t - s)⁻¹ • r t) L (𝓝 0) :=
      (hr'.trans_isBigO hδO).tendsto_inv_smul_nhds_zero
    have hδ : Tendsto (fun t => (t - s)⁻¹ • δ t) L (𝓝 (eA.symm (B V))) := by
      have := (eA.symm.continuous.tendsto _).comp (hsl.sub hrt)
      rw [sub_zero] at this
      refine this.congr fun t => ?_
      simp only [comp_apply, r, ← smul_sub, sub_sub_cancel, map_smul, ← heA]
      simp
    have hW : (D J (c J (γ s))).inverse V = eA.symm (B V) := by
      obtain ⟨eD, heD⟩ := hDi J _ (hcS J _ hs)
      apply eA.injective
      rw [eA.apply_symm_apply, show eA (_ : Fin (d J) → ℝ) = A _ from congrArg (fun f :
        (Fin (d J) → ℝ) →L[ℝ] E4 => f _) heA.symm |>.symm]
      show B (D J (c J (γ s)) _) = B V
      rw [← heD, ContinuousLinearMap.inverse_equiv]
      simp
    rw [ContinuousLinearMap.comp_apply, hW]
    refine (((ι J).continuous.tendsto _).comp hδ).congr' (hev.mono fun t ht => ?_)
    simp only [comp_apply, δ, map_smul, hdiff J _ _ ht hs]
  · -- charts
    simp only [dif_pos hj]
    set J : {j // IsTop T j} := ⟨j, hj⟩
    set φ := extChartAt (𝓡 4) y₀
    set c₀ := c J y₀
    have hc₀ : c₀ ∈ S J := hcS J _ hy₀
    have hFcont : ContinuousWithinAt (F J) (S J) c₀ := (hFs J).continuousOn c₀ hc₀
    obtain ⟨U, hUo, hcU, hUS⟩ : ∃ U, IsOpen U ∧ c₀ ∈ U ∧
        ∀ p ∈ S J ∩ U, F J p ∈ (chartAt E4 y₀).source := by
      have h0 : F J c₀ ∈ (chartAt E4 y₀).source := by
        rw [show F J c₀ = y₀ from hFy J y₀ hy₀]; exact mem_chart_source _ _
      obtain ⟨U, hU, hUo, hcU⟩ := mem_nhdsWithin.1
        (hFcont.preimage_mem_nhdsWithin ((chartAt E4 y₀).open_source.mem_nhds h0))
      exact ⟨U, hU, hUo, fun p hp => hcU ⟨hp.2, hp.1⟩⟩
    obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.1 hUo c₀ hcU
    set S' := S J ∩ Metric.ball c₀ ρ
    have hS'c : Convex ℝ S' := (hSc J).inter (convex_ball _ _)
    have hS'i : (interior S').Nonempty := by
      rw [interior_inter, Metric.isOpen_ball.interior_eq]
      exact closure_inter_open_nonempty_iff Metric.isOpen_ball |>.1
        ⟨c₀, (hSc J).closure_interior_eq_closure_of_nonempty_interior (hSi J) |>.symm ▸
          subset_closure hc₀, Metric.mem_ball_self hρ⟩
    have hu := uniqueDiffOn_convex hS'c hS'i
    have hCD : ContDiffOn ℝ 1 (φ ∘ F J) S' :=
      contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_extChartAt (n := 1)).comp
        ((hFs J).mono inter_subset_left) fun p hp => hUS p ⟨hp.1, hρU hp.2⟩)
    set A : M → E4 →L[ℝ] (Fin T.numVertices → ℝ) := fun y =>
      (ι J).comp (fderivWithin ℝ (φ ∘ F J) S' (c J y)).inverse
    have hnear : ∀ᶠ y in 𝓝[{y | coord T y ∈ closedFace j}] y₀,
        coord T y ∈ closedFace j ∧ y ∈ (chartAt E4 y₀).source ∧ c J y ∈ Metric.ball c₀ ρ :=
      eventually_mem_nhdsWithin.and ((eventually_nhdsWithin_of_eventually_nhds
        ((chartAt E4 y₀).open_source.eventually_mem (mem_chart_source _ _))).and
        (eventually_nhdsWithin_of_eventually_nhds
          ((hcc J).continuousAt.eventually (Metric.ball_mem_nhds c₀ hρ))))
    set B : M → E4 →L[ℝ] E4 := fun y => mfderiv (𝓡 4) 𝓘(ℝ, E4) φ y
    have hfd : ∀ y, coord T y ∈ closedFace j → y ∈ (chartAt E4 y₀).source →
        c J y ∈ Metric.ball c₀ ρ → fderivWithin ℝ (φ ∘ F J) S' (c J y) =
          (B y).comp (D J (c J y)) := fun y hy hsrc hb => by
      have h : HasFDerivWithinAt (φ ∘ F J) ((B y).comp (D J (c J y))) (S J) (c J y) :=
        hread J y₀ y hy hsrc
      exact (h.mono inter_subset_left).fderivWithin (hu _ ⟨hcS J y hy, hb⟩)
    have hinv : ∀ y, coord T y ∈ closedFace j → y ∈ (chartAt E4 y₀).source →
        c J y ∈ Metric.ball c₀ ρ → (fderivWithin ℝ (φ ∘ F J) S' (c J y)).IsInvertible :=
      fun y hy hsrc hb => by
        rw [hfd y hy hsrc hb]
        exact (isInvertible_mfderiv_extChartAt (by rwa [extChartAt_source])).comp
          (hDi J _ (hcS J y hy))
    have hy₀' : y₀ ∈ (chartAt E4 y₀).source := mem_chart_source _ _
    refine ⟨A, ?_, ?_, ?_⟩
    · obtain ⟨e₀, he₀⟩ := hinv y₀ hy₀ hy₀' (Metric.mem_ball_self hρ)
      have h1 : ContinuousWithinAt (fun y => fderivWithin ℝ (φ ∘ F J) S' (c J y))
          {y | coord T y ∈ closedFace j} y₀ := by
        have h := (hCD.continuousOn_fderivWithin hu le_rfl) c₀ ⟨hc₀, Metric.mem_ball_self hρ⟩
        refine ContinuousWithinAt.comp_of_mem_nhdsWithin_image h (hcc J).continuousWithinAt ?_
        rw [show S' = S J ∩ Metric.ball c₀ ρ from rfl]
        refine inter_mem ?_ (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hρ))
        refine mem_of_superset self_mem_nhdsWithin ?_
        rintro _ ⟨y, hy, rfl⟩
        exact hcS J y hy
      have h2 := (contDiffAt_map_inverse (𝕜 := ℝ) (n := 0) e₀).continuousAt
      rw [he₀] at h2
      exact ((continuous_const.clm_comp continuous_id).continuousAt.comp
        h2).comp_continuousWithinAt (f := fun y => fderivWithin ℝ (φ ∘ F J) S' (c J y)) h1
    · filter_upwards [hnear] with y ⟨hy, hsrc, hb⟩ V
      show _ = A y (B y V)
      simp only [A, ContinuousLinearMap.comp_apply, hfd y hy hsrc hb]
      obtain ⟨e₁, he₁⟩ := hDi J _ (hcS J y hy)
      obtain ⟨e₂, he₂⟩ : (B y).IsInvertible := isInvertible_mfderiv_extChartAt (I := 𝓡 4)
        (show y ∈ (extChartAt (𝓡 4) y₀).source by rwa [extChartAt_source])
      rw [← he₁, ← he₂, show (e₂ : E4 →L[ℝ] E4).comp (e₁ : (Fin (d J) → ℝ) →L[ℝ] E4) =
          ((e₁.trans e₂ : (Fin (d J) → ℝ) ≃L[ℝ] E4) : (Fin (d J) → ℝ) →L[ℝ] E4) from rfl,
        ContinuousLinearMap.inverse_equiv, ContinuousLinearMap.inverse_equiv]
      simp
    · intro η hη
      obtain ⟨e₀, he₀⟩ := hinv y₀ hy₀ hy₀' (Metric.mem_ball_self hρ)
      set L : E4 →L[ℝ] (Fin (d J) → ℝ) := (e₀.symm : E4 →L[ℝ] (Fin (d J) → ℝ))
      obtain ⟨η', hη', hη1, hη2⟩ : ∃ η' > (0 : ℝ), ‖L‖ * η' ≤ 1 / 2 ∧
          2 * ‖ι J‖ * (‖L‖ * ‖L‖) * η' ≤ η := by
        refine ⟨min (1 / (2 * (‖L‖ + 1))) (η / (2 * ‖ι J‖ * (‖L‖ * ‖L‖) + 1)), by positivity,
          ?_, ?_⟩
        · refine (mul_le_mul_of_nonneg_left (min_le_left _ _) (norm_nonneg L)).trans ?_
          rw [mul_one_div, div_le_iff₀ (by positivity)]
          linarith
        · refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans ?_
          rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_add, mul_one, mul_comm η]
          linarith
      have hc := (hCD.continuousOn_fderivWithin hu le_rfl) c₀ ⟨hc₀, Metric.mem_ball_self hρ⟩
      obtain ⟨ρ', hρ', hball⟩ := Metric.continuousWithinAt_iff.1 hc η' hη'
      set S'' := S' ∩ Metric.ball c₀ ρ'
      have hest : ∀ p ∈ S'', ∀ p' ∈ S'', ‖(φ ∘ F J) p - (φ ∘ F J) p' -
          (e₀ : (Fin (d J) → ℝ) →L[ℝ] E4) (p - p')‖ ≤ η' * ‖p - p'‖ := fun p hp p' hp' =>
        (hS'c.inter (convex_ball _ _)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
          (fun z hz => ((hCD.differentiableOn one_ne_zero) z hz.1).hasFDerivWithinAt.mono
            inter_subset_left)
          (fun z hz => by rw [he₀, ← dist_eq_norm]; exact (hball hz.1 hz.2).le) hp' hp
      refine ⟨c J ⁻¹' (Metric.ball c₀ ρ ∩ Metric.ball c₀ ρ'),
        (hcc J).continuousAt.preimage_mem_nhds (inter_mem (Metric.ball_mem_nhds _ hρ)
          (Metric.ball_mem_nhds _ hρ')), fun y hy y' hy' hyj hyj' => ?_⟩
      have hAe : A y₀ = (ι J).comp L := by
        show (ι J).comp (fderivWithin ℝ (φ ∘ F J) S' (c J y₀)).inverse = _
        rw [← he₀, ContinuousLinearMap.inverse_equiv]
      set δ := c J y - c J y'
      set Δ := φ y - φ y'
      have hr : ‖Δ - e₀ δ‖ ≤ η' * ‖δ‖ := by
        have h := hest (c J y) ⟨⟨hcS J y hyj, hy.1⟩, hy.2⟩ (c J y') ⟨⟨hcS J y' hyj', hy'.1⟩, hy'.2⟩
        simp only [comp_apply, show F J (c J y) = y from hFy J y hyj,
          show F J (c J y') = y' from hFy J y' hyj', ContinuousLinearEquiv.coe_coe] at h
        exact h
      have hsplit : δ - L Δ = -L (Δ - e₀ δ) := by simp [L]
      have h1 : ‖δ - L Δ‖ ≤ ‖L‖ * (η' * ‖δ‖) := by
        rw [hsplit, norm_neg]
        exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hr (norm_nonneg L))
      have h2 : ‖δ‖ ≤ 2 * ‖L‖ * ‖Δ‖ := by
        have h3 := (norm_le_norm_add_norm_sub' δ (L Δ)).trans (add_le_add (L.le_opNorm Δ) h1)
        nlinarith [norm_nonneg δ]
      rw [hAe, hdiff J y y' hyj hyj', ContinuousLinearMap.comp_apply, ← map_sub]
      calc ‖ι J (δ - L Δ)‖ ≤ ‖ι J‖ * ‖δ - L Δ‖ := (ι J).le_opNorm _
        _ ≤ ‖ι J‖ * (‖L‖ * (η' * (2 * ‖L‖ * ‖Δ‖))) := by
          refine mul_le_mul_of_nonneg_left (h1.trans ?_) (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hη'.le) (norm_nonneg L)
        _ = 2 * ‖ι J‖ * (‖L‖ * ‖L‖) * η' * ‖Δ‖ := by ring
        _ ≤ η * ‖Δ‖ := mul_le_mul_of_nonneg_right hη2 (norm_nonneg _)
  · -- the carrier
    rcases em (∃ j : {j // IsTop T j}, coord T y ∈ closedFace j.1) with ⟨J₀, hJ₀⟩ | hno
    swap
    · exact ⟨0, fun j hj hy => absurd ⟨⟨j, hj⟩, hy⟩ hno⟩
    refine ⟨D J₀ (c J₀ y) (π J₀ v), fun j hj hy => ?_⟩
    simp only [dif_pos hj]
    set J : {j // IsTop T j} := ⟨j, hj⟩
    set a := coord T y
    -- a short segment in the closed face of the carrier
    obtain ⟨δ, hδ, hseg⟩ : ∃ δ > (0 : ℝ), ∀ t ∈ Icc 0 δ, ∀ i, 0 ≤ a i + t * v i := by
      have hall : ∀ᶠ t in 𝓝[≥] (0 : ℝ), ∀ i, 0 ≤ a i + t * v i := by
        refine eventually_all.2 fun i => ?_
        rcases ((coord_mem_stdSimplex T y).1 i).eq_or_lt with h | h
        · exact Eventually.of_forall fun t => by simp [a, ← h, hv i h.symm]
        · have hc : Continuous fun t : ℝ => a i + t * v i := by fun_prop
          have ht := hc.tendsto 0
          simp only [zero_mul, add_zero] at ht
          exact ((ht.eventually (lt_mem_nhds h)).mono fun t ht => ht.le).filter_mono
            nhdsWithin_le_nhds
      exact mem_nhdsGE_iff_exists_Icc_subset.1 hall |>.imp fun δ h => ⟨h.1, h.2⟩
    have hmem : ∀ (K : {j // IsTop T j}), a ∈ closedFace K.1 → ∀ t ∈ Icc 0 δ,
        a + t • v ∈ closedFace K.1 := fun K hK t ht =>
      TriangulationB.add_mem_closedFace hK (fun i hi => by simp [hv i (hK.2 i hi)])
        (by simp [← Finset.mul_sum, hsum]) fun i _ => hseg t ht i
    have hvj : ∀ (K : {j // IsTop T j}), a ∈ closedFace K.1 → ∀ i, i ∉ K.1 → v i = 0 :=
      fun K hK i hi => hv i (hK.2 i hi)
    set μ : ℝ → M := fun t => F J₀ (c J₀ y + t • π J₀ v)
    have hpath : ∀ (K : {j // IsTop T j}), a ∈ closedFace K.1 → ∀ t ∈ Icc 0 δ,
        c K y + t • π K v ∈ S K ∧ F K (c K y + t • π K v) = μ t := fun K hK t ht => by
      have hcoe : ∀ (L : {j // IsTop T j}), a ∈ closedFace L.1 →
          c L y + t • π L v = π L (a + t • v - a₀ L) := fun L _ => by
        simp only [c, a, map_sub, map_add, map_smul]
        abel
      have hpt : ∀ (L : {j // IsTop T j}) (hL : a ∈ closedFace L.1),
          c L y + t • π L v ∈ S L ∧ coord T (F L (c L y + t • π L v)) = a + t • v := fun L hL => by
        have h := hπ L _ (hmem L hL t ht)
        rw [← hcoe L hL] at h
        exact ⟨h.1, (hFc L _ h.1).trans h.2⟩
      refine ⟨(hpt K hK).1, T.toHomeomorph.symm.injective (Subtype.ext ?_)⟩
      exact (hpt K hK).2.trans (hpt J₀ hJ₀).2.symm
    have hderiv : ∀ (K : {j // IsTop T j}) (hK : a ∈ closedFace K.1),
        HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡 4) μ (Icc 0 δ) 0
          ((D K (c K y)).comp (ContinuousLinearMap.toSpanSingleton ℝ (π K v))) := fun K hK => by
      have hl : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (d K) → ℝ) (fun t : ℝ => c K y + t • π K v)
          (Icc 0 δ) 0 (ContinuousLinearMap.toSpanSingleton ℝ (π K v)) :=
        hasMFDerivWithinAt_iff_hasFDerivWithinAt.2
          ((((hasDerivAt_id (0 : ℝ)).smul_const (π K v)).const_add
            (c K y)).hasDerivWithinAt.congr_deriv (one_smul ℝ _)).hasFDerivWithinAt
      have hF := ((hFs K _ (hcS K y hK)).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt
      have h0 : c K y + (0 : ℝ) • π K v = c K y := by simp
      refine ((HasMFDerivWithinAt.comp (x := (0 : ℝ)) (by rw [h0]; exact hF) hl
        fun t ht => (hpath K hK t ht).1)).congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun t ht => ((hpath K hK t ht).2).symm) ?_
      exact ((hpath K hK 0 ⟨le_rfl, hδ.le⟩).2).symm
    have heq : D J (c J y) ((1 : ℝ) • π J v) = D J₀ (c J₀ y) ((1 : ℝ) • π J₀ v) :=
      congrArg (fun A : ℝ →L[ℝ] E4 => A 1)
        ((((uniqueDiffOn_Icc hδ) 0 ⟨le_rfl, hδ.le⟩).uniqueMDiffWithinAt).eq (hderiv J hy)
          (hderiv J₀ hJ₀))
    rw [one_smul, one_smul] at heq
    obtain ⟨e, he⟩ := hDi J _ (hcS J y hy)
    change ι J ((D J (c J y)).inverse (D J₀ (c J₀ y) (π J₀ v))) = v
    rw [show D J₀ (c J₀ y) (π J₀ v) = D J (c J y) (π J v) from heq.symm, ← he]
    simp only [ContinuousLinearMap.inverse_equiv, ContinuousLinearEquiv.coe_coe,
      e.symm_apply_apply]
    exact hιπ J v (hvj J hy) hsum
  · -- the directions of a simplex
    simp only [dif_pos hj]
    set J : {j // IsTop T j} := ⟨j, hj⟩
    obtain ⟨e, he⟩ := hDi J _ (hcS J y hy)
    rw [← he, ContinuousLinearMap.inverse_equiv]
    exact ⟨(LeftInverse.injective (g := π J) (hπι J)).comp e.symm.injective,
      fun V => hιs J (e.symm V),
      fun v hv hsum => ⟨e (π J v), by simpa using hιπ J v hv hsum⟩⟩

end HandleCalculus.ChainMail

end
