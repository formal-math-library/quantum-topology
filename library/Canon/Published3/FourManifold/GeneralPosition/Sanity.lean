/-
Tests for discs and spheres of a 4-manifold which meet in simple points.
-/
import Canon.Published3.FourManifold.GeneralPosition
import Canon.Lemmas.DiscEmbedding.Generic.Push
import Canon.Lemmas.Links3.FourManifold.FlatDisc

/-!
# Tests for discs and spheres which meet in simple points

* An embedded disc and an embedded sphere meet in simple points when they are transverse and the
  sphere misses the edge of the disc.
* A flat disc and a round sphere meet in one simple point.  They do not meet in simple points when
  the disc or the sphere is doubled, when they touch, or when they meet at the edge of the disc.
* Smooth families without common points meet in simple points, and so does every part of two
  families which do.  A disc or a sphere which is bent along a curve is excluded.
-/

namespace Published3.FourManifold.GeneralPositionSanity

open Set Function Metric
open scoped ContDiff Manifold
open TopologicalFour.HalfSpaceModels Published3.Links.FourManifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  {ι κ ι' κ' : Type*} {D : ι → EuclideanSpace ℝ (Fin 2) → M}
  {S : κ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M}

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] in
theorem mem_commonPoints {i : ι} {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ closedBall 0 1) {j : κ}
    {y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (h : D i x = S j y) :
    D i x ∈ commonPoints D S :=
  ⟨mem_iUnion.2 ⟨i, x, hx, rfl⟩, mem_iUnion.2 ⟨j, y, h.symm⟩⟩

variable [IsManifold (𝓡∂ 4) ∞ M]

/-- Smooth discs and spheres without common points meet in simple points. -/
theorem meetInSimplePoints_of_forall_ne
    (hD : ∀ i, ContMDiffOn (𝓡 2) (𝓡∂ 4) ∞ (D i) (closedBall 0 1))
    (hS : ∀ j, ContMDiff (𝓡 2) (𝓡∂ 4) ∞ (S j))
    (h : ∀ i, ∀ x ∈ closedBall 0 1, ∀ j y, D i x ≠ S j y) : MeetInSimplePoints D S := by
  have h0 : commonPoints D S = ∅ := by
    refine eq_empty_of_forall_notMem fun p hp => ?_
    obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hp.1
    obtain ⟨j, y, hy⟩ := mem_iUnion.1 hp.2
    exact h i x hx j y hy.symm
  exact ⟨hD, hS, by simp [h0], by simp [h0], by simp [h0], fun i x hx j y he => absurd he (h i x hx j y),
    fun i x hx j y he => absurd he (h i x hx j y)⟩

/-- If two families meet in simple points, so do two parts of them. -/
theorem MeetInSimplePoints.comp (h : MeetInSimplePoints D S) {e : ι' → ι} (he : Injective e)
    {e' : κ' → κ} (he' : Injective e') :
    MeetInSimplePoints (fun i => D (e i)) fun j => S (e' j) := by
  have hsub : commonPoints (fun i => D (e i)) (fun j => S (e' j)) ⊆ commonPoints D S := by
    rintro p ⟨hp, hp'⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    obtain ⟨j, hj⟩ := mem_iUnion.1 hp'
    exact ⟨mem_iUnion.2 ⟨e i, hi⟩, mem_iUnion.2 ⟨e' j, hj⟩⟩
  refine ⟨fun i => h.contMDiffOn_disc (e i), fun j => h.contMDiff_sphere (e' j),
    h.finite.subset hsub, fun p hp => ?_, fun p hp => ?_,
    fun i x hx j => h.mem_ball (e i) x hx (e' j), fun i x hx j => h.transverse (e i) x hx (e' j)⟩
  · obtain ⟨i, x, hx, hp'⟩ := mem_iUnion.1 hp.1
    refine ⟨(i, x), ⟨hx, hp'⟩, fun y hy => ?_⟩
    have := (h.existsUnique_disc p (hsub hp)).unique (y₁ := (e y.1, y.2)) (y₂ := (e i, x)) hy
      ⟨hx, hp'⟩
    exact Prod.ext (he (Prod.ext_iff.1 this).1) (Prod.ext_iff.1 this).2
  · obtain ⟨j, x, hp'⟩ := mem_iUnion.1 hp.2
    refine ⟨(j, x), hp', fun y hy => ?_⟩
    have := (h.existsUnique_sphere p (hsub hp)).unique (y₁ := (e' y.1, y.2)) (y₂ := (e' j, x)) hy
      hp'
    exact Prod.ext (he' (Prod.ext_iff.1 this).1) (Prod.ext_iff.1 this).2

/-- **Transverse surfaces.**  An embedded disc and an embedded sphere meet in simple points when they
are transverse and the sphere misses the edge of the disc. -/
theorem meetInSimplePoints_of_transverse [T2Space M] {D : EuclideanSpace ℝ (Fin 2) → M}
    {S : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M} (hD : ContMDiff (𝓡 2) (𝓡∂ 4) ∞ D)
    (hS : ContMDiff (𝓡 2) (𝓡∂ 4) ∞ S) (hDi : InjOn D (closedBall 0 1)) (hSi : Injective S)
    (h : Manifold.Transverse (𝓡 2) (𝓡 2) (𝓡∂ 4) D S) (he : ∀ x ∈ sphere 0 1, ∀ y, D x ≠ S y) :
    MeetInSimplePoints (fun _ : Unit => D) fun _ : Unit => S := by
  have hK : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ
      (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) :=
    (isCompact_closedBall 0 1).prod isCompact_univ
  have hfin := DiscEmbedding.finite_inter_of_eventually (P := {p | D p.1 = S p.2}) hK fun z _ => by
    by_cases hz : D z.1 = S z.2
    · obtain ⟨W, hW, h1⟩ := h.exists_mem_nhds_forall_eq (hD.of_le (by simp)) (hS.of_le (by simp))
        (by simp) hz
      exact Filter.mem_of_superset hW h1
    · have h1 : IsClosed {p : EuclideanSpace ℝ (Fin 2) × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
          D p.1 = S p.2} := isClosed_eq (hD.continuous.comp continuous_fst)
            (hS.continuous.comp continuous_snd)
      exact Filter.mem_of_superset (h1.isOpen_compl.mem_nhds hz) fun p hp hp' => absurd hp' hp
  refine ⟨fun _ => hD.contMDiffOn, fun _ => hS, (hfin.image fun p => D p.1).subset ?_,
    fun p hp => ?_, fun p hp => ?_, fun _ x hx _ y hxy => ?_, fun _ x _ _ y => h x y⟩
  · rintro p ⟨hp, hp'⟩
    obtain ⟨_, x, hx, rfl⟩ := mem_iUnion.1 hp
    obtain ⟨_, y, hy⟩ := mem_iUnion.1 hp'
    exact ⟨(x, y), ⟨⟨hx, trivial⟩, hy.symm⟩, rfl⟩
  · obtain ⟨_, x, hx, rfl⟩ := mem_iUnion.1 hp.1
    exact ⟨((), x), ⟨hx, rfl⟩, fun y hy => Prod.ext rfl (hDi hy.1 hx hy.2)⟩
  · obtain ⟨_, y, rfl⟩ := mem_iUnion.1 hp.2
    exact ⟨((), y), rfl, fun z hz => Prod.ext rfl (hSi hz)⟩
  · rw [mem_ball_zero_iff]
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 hx) fun h1 => he x ?_ y hxy
    exact mem_sphere_zero_iff_norm.2 h1

/-- A disc and a sphere which meet in simple points, all of them on the closed unit disc, are
transverse maps. -/
theorem MeetInSimplePoints.transverse_maps (h : MeetInSimplePoints D S) {i : ι} {j : κ}
    (hi : ∀ x y, D i x = S j y → x ∈ closedBall 0 1) :
    Manifold.Transverse (𝓡 2) (𝓡 2) (𝓡∂ 4) (D i) (S j) :=
  fun x y he => h.transverse i x (hi x y he) j y he

/-- Value: a flat disc and a round sphere meet in one simple point. -/
theorem meetInSimplePoints_flatDisc :
    MeetInSimplePoints (fun _ : Unit => flatDisc 0) fun _ : Unit => crossingSphere 1 0 := by
  have key : ∀ u ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, ∀ y,
      flatDisc 0 u = crossingSphere 1 0 y ↔ u = 0 ∧ y = westPole := fun u hu y => by
    simpa using flatDisc_eq_crossingSphere_one_iff 0 0 hu y
  have h0 : flatDisc 0 0 = crossingSphere 1 0 westPole := (key 0 (by simp) _).2 ⟨rfl, rfl⟩
  have hc : ∀ p ∈ commonPoints (fun _ : Unit => flatDisc 0) (fun _ : Unit => crossingSphere 1 0),
      p = flatDisc 0 0 := by
    rintro p ⟨hp, hp'⟩
    obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 hp
    obtain ⟨j, y, hy⟩ := mem_iUnion.1 hp'
    exact congrArg (flatDisc 0) ((key u hu y).1 hy.symm).1
  refine ⟨fun _ => (contMDiff_flatDisc 0).contMDiffOn, fun _ => contMDiff_crossingSphere 1 0,
    (finite_singleton (flatDisc 0 0)).subset hc, fun p hp => ?_, fun p hp => ?_,
    fun _ u hu _ y he => ?_, fun _ u hu _ y he => ?_⟩
  · rw [hc p hp]
    exact ⟨((), 0), ⟨by simp, rfl⟩, fun x hx =>
      Prod.ext rfl ((key x.2 hx.1 westPole).1 (hx.2.trans h0)).1⟩
  · rw [hc p hp]
    exact ⟨((), westPole), h0.symm, fun y hy => Prod.ext rfl ((key 0 (by simp) y.2).1 hy.symm).2⟩
  · rw [((key u hu y).1 he).1]
    simp
  · rw [((key u hu y).1 he).2]
    exact surjective_sumDeriv_flatDisc 0 0 1 u

theorem flatDisc_zero_eq (n : ℕ) : flatDisc (3 * n) 0 = crossingSphere 1 (3 * n) westPole :=
  (flatDisc_eq_crossingSphere_one_iff n n (by simp) _).2 ⟨rfl, rfl, rfl⟩

/-- A point where the sphere crosses two sheets of the discs is not simple. -/
theorem not_meetInSimplePoints_two_discs :
    ¬ MeetInSimplePoints (fun _ : Bool => flatDisc 0) fun _ : Unit => crossingSphere 1 0 := by
  intro h
  have h0 : flatDisc 0 0 = crossingSphere 1 0 westPole := by simpa using flatDisc_zero_eq 0
  have := (h.existsUnique_disc _ (mem_commonPoints (i := true) (j := ()) (by simp) h0)).unique
    (y₁ := (true, 0)) (y₂ := (false, 0)) ⟨by simp, rfl⟩ ⟨by simp, rfl⟩
  simp at this

/-- A point where the disc crosses two sheets of the spheres is not simple. -/
theorem not_meetInSimplePoints_two_spheres :
    ¬ MeetInSimplePoints (fun _ : Unit => flatDisc 0) fun _ : Bool => crossingSphere 1 0 := by
  intro h
  have h0 : flatDisc 0 0 = crossingSphere 1 0 westPole := by simpa using flatDisc_zero_eq 0
  have := (h.existsUnique_sphere _ (mem_commonPoints (i := ()) (j := true) (by simp) h0)).unique
    (y₁ := (true, westPole)) (y₂ := (false, westPole)) h0.symm h0.symm
  simp at this

/-- A disc and a sphere which touch do not meet in simple points. -/
theorem not_meetInSimplePoints_tangentSphere :
    ¬ MeetInSimplePoints (fun _ : Unit => flatDisc 0) fun _ : Unit => tangentSphere := by
  intro h
  let y : Sphere := ⟨!₂[-1, 0, 0], by simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]⟩
  refine not_surjective_sumDeriv_tangentSphere 0 0 y (h.transverse () 0 (by simp) () y ?_)
  refine Subtype.ext ?_
  ext k
  fin_cases k <;> simp [flatDisc, tangentSphere, y]
  norm_num

/-- A sphere through a point of the edge of the disc does not meet it in simple points. -/
theorem not_meetInSimplePoints_edge :
    ¬ MeetInSimplePoints (fun _ : Unit => flatDisc 0) fun _ : Unit => crossingSphere 2 0 := by
  intro h
  have := h.mem_ball () (EuclideanSpace.single 0 1) (by simp) () westPole
    ((flatDisc_eq_crossingSphere_iff _ _ _ _ _).2 (by simp [westPole]; norm_num))
  simp at this

/-- Infinitely many discs, each crossing a sphere of its own, do not meet the spheres in simple
points: there are too many common points. -/
theorem not_meetInSimplePoints_stack :
    ¬ MeetInSimplePoints (fun n : ℕ => flatDisc (3 * n)) fun n : ℕ => crossingSphere 1 (3 * n) := by
  intro h
  have hinj : Injective fun n : ℕ => flatDisc (3 * n) 0 := fun m n hmn => by
    have := congrArg (fun w : EuclideanHalfSpace 4 => w.1 3) hmn
    simpa [flatDisc] using this
  refine infinite_of_injective_forall_mem hinj (fun n => ?_) h.finite
  exact mem_commonPoints (i := n) (by simp) (flatDisc_zero_eq n)

/-- A disc which is bent along a line is excluded, even when there are no spheres. -/
theorem not_meetInSimplePoints_bentDisc :
    ¬ MeetInSimplePoints (fun _ : Unit => bentDisc)
      fun j : Empty => (j.elim : Sphere → EuclideanHalfSpace 4) :=
  fun h => not_contMDiffOn_bentDisc (h.contMDiffOn_disc ())

/-- A sphere which is folded along a circle is excluded, even when there are no discs. -/
theorem not_meetInSimplePoints_bentSphere :
    ¬ MeetInSimplePoints
      (fun i : Empty => (i.elim : EuclideanSpace ℝ (Fin 2) → EuclideanHalfSpace 4))
      fun _ : Unit => bentSphere :=
  fun h => not_contMDiff_bentSphere (h.contMDiff_sphere ())

end Published3.FourManifold.GeneralPositionSanity
