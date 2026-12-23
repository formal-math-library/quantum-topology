import Canon.CobordismProgram.InfiniteLoop
import Canon.Published5.ManifoldSpectrum
import Canon.Published5.ManifoldStabilisation.Sanity

/-!
# Tests for the spectrum of the spaces of closed manifolds

* The structure map sends a number `c` and a manifold `M` to `M × {c}`, with the structure of `M`.
  For `c = 0` this is the stabilised manifold; as `c` tends to `±∞` it tends to the empty manifold.
* The structure map takes the base point as value only where it must: at the ends of the interval
  and at the empty manifold.
* The induced map `Ω^q Ψ_E(ℝ^(1+q)) → Ω^(q+1) Ψ_E(ℝ^(2+q))`: the new coordinate of a loop moves the
  manifolds along the new axis.
* Example: a point of the line gives the points of a vertical line in the plane.
-/

namespace Published5.ManifoldSpectrumSanity

open Bundle CobordismProgram Filter HigherBord Set StabilisationSanity Topology
open scoped unitInterval

section Structure

variable {X : Type} {F : Type} {E : X → Type} [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {d N : ℕ}
  {M : ManifoldSpace F E d (EuclideanSpace ℝ (Fin N))}

/-- The structure map of the spectrum, with values in the space of manifolds. -/
noncomputable def suspend (M : ManifoldSpace F E d (EuclideanSpace ℝ (Fin N))) (t : I) :
    ManifoldSpace F E d (EuclideanSpace ℝ (Fin (N + 1))) :=
  (manifoldSpectrum F E d).structMap N (t, M)

/-- The structure map moves the stabilised manifold by the vector `(0, c)`. -/
theorem suspend_sigmoid (c : ℝ) : suspend M (unitInterval.sigmoid c) =
    (stabilise F E d N M).translate (EuclideanSpace.single (Fin.last N) c :) := by
  change ManifoldSpace.translate (lastAxis N (loopCoordinate _)) _ = _
  rw [loopCoordinate_sigmoid]
  rfl

/-- The first coordinates of a vector do not change when it moves along the last axis. -/
theorem firstCoordinates_sub_single (y : EuclideanSpace ℝ (Fin (N + 1))) (c : ℝ) :
    firstCoordinates (y - EuclideanSpace.single (Fin.last N) c) = firstCoordinates y := by
  ext i
  simp [firstCoordinates]

/-- The points of the value of the structure map are those of `M × {c}`. -/
theorem mem_suspend_iff {c : ℝ} {y : EuclideanSpace ℝ (Fin (N + 1))} :
    y ∈ (suspend M (unitInterval.sigmoid c)).manifold.1 ↔
      firstCoordinates y ∈ M.manifold.1 ∧ y (Fin.last N) = c := by
  rw [suspend_sigmoid]
  refine mem_stabilise_iff.trans ?_
  rw [firstCoordinates_sub_single, PiLp.sub_apply, PiLp.single_apply, if_pos rfl, sub_eq_zero]

/-- The structure of `M × {c}` has the values of the structure of `M`. -/
theorem suspend_toFun {c : ℝ} (q : tangentVectors (suspend M (unitInterval.sigmoid c)).manifold.1)
    (h : (firstCoordinates q.1.1, firstCoordinates q.1.2) ∈ tangentVectors M.manifold.1) :
    (suspend M (unitInterval.sigmoid c)).toFun q = M.toFun ⟨_, h⟩ := by
  obtain ⟨q, hq⟩ := q
  have hq' := hq
  rw [suspend_sigmoid] at hq'
  refine (toFun_congr (suspend_sigmoid c) q hq hq').trans (congrArg M.toFun (Subtype.ext ?_))
  exact Prod.ext (firstCoordinates_sub_single _ c) rfl

/-- In the middle of the interval the structure map is stabilisation. -/
theorem suspend_half : suspend M ⟨1 / 2, by norm_num, by norm_num⟩ = stabilise F E d N M := by
  have h : (⟨1 / 2, by norm_num, by norm_num⟩ : I) = unitInterval.sigmoid 0 :=
    Subtype.ext ((one_div 2).trans Real.sigmoid_zero.symm)
  rw [h]
  refine ManifoldSpace.ext (Set.ext fun y => mem_suspend_iff.trans mem_stabilise_iff.symm)
    fun q hq hq' => suspend_toFun _ (mem_tangentVectors_stabilise_iff.1 hq').1

/-- The manifolds `M × {c}` depend continuously on the point of the interval. -/
theorem continuous_suspend : Continuous (suspend M) :=
  ((manifoldSpectrum F E d).structMap N).continuous.comp (.prodMk_left M)

/-- As `c` grows, the manifolds `M × {c}` tend to the empty manifold. -/
theorem tendsto_suspend_atTop :
    Tendsto (fun c => suspend M (unitInterval.sigmoid c)) atTop (𝓝 .empty) := by
  have h1 : suspend M 1 = .empty := (manifoldSpectrum F E d).structMap_one N M
  rw [← h1]
  exact (continuous_suspend.tendsto 1).comp unitInterval.tendsto_sigmoid_atTop

/-- As `c` falls, the manifolds `M × {c}` tend to the empty manifold. -/
theorem tendsto_suspend_atBot :
    Tendsto (fun c => suspend M (unitInterval.sigmoid c)) atBot (𝓝 .empty) := by
  have h1 : suspend M 0 = .empty := (manifoldSpectrum F E d).structMap_zero N M
  rw [← h1]
  exact (continuous_suspend.tendsto 0).comp unitInterval.tendsto_sigmoid_atBot

/-- The structure map takes the base point as value only at the ends of the interval and at the
empty manifold. -/
theorem suspend_eq_empty_iff {t : I} : suspend M t = .empty ↔ t = 0 ∨ t = 1 ∨ M = .empty := by
  constructor
  · intro h
    by_contra! ht
    have : t ∈ range unitInterval.sigmoid := by
      rw [unitInterval.range_sigmoid]
      exact ⟨unitInterval.pos_iff_ne_zero.2 ht.1, unitInterval.lt_one_iff_ne_one.2 ht.2.1⟩
    obtain ⟨c, rfl⟩ := this
    refine ht.2.2 (ManifoldSpace.eq_empty (eq_empty_of_forall_notMem fun x hx => ?_))
    have hy : addLast N x + EuclideanSpace.single (Fin.last N) c ∈
        (suspend M (unitInterval.sigmoid c)).manifold.1 := by
      rw [suspend_sigmoid]
      change _ - _ ∈ (stabilise F E d N M).manifold.1
      rw [add_sub_cancel_right]
      exact mem_image_of_mem _ hx
    rw [h] at hy
    exact hy
  · rintro (rfl | rfl | rfl)
    · exact (manifoldSpectrum F E d).structMap_zero N M
    · exact (manifoldSpectrum F E d).structMap_one N M
    · exact (manifoldSpectrum F E d).structMap_base N t

/-- The map `Ω^q Ψ_E(ℝ^(1+q)) → Ω^(q+1) Ψ_E(ℝ^(2+q))` of the spectrum, shifted by one: the first
coordinate of the new loop moves the manifold along the new axis. -/
theorem loopStageSucc_apply {q : ℕ} (γ : GenLoop (Fin q)
    (ManifoldSpace F E d (EuclideanSpace ℝ (Fin (1 + q)))) .empty) (y : Fin (q + 1) → I) :
    (loopStageSucc (spectrumShift (manifoldSpectrum F E d) 1) q γ).1 y =
      suspend (γ fun i => y i.succ) (y 0) :=
  rfl

end Structure

/-- The point `a` of the line and the number `c` give the point `(a, c)` of the plane. -/
theorem suspend_point (a c : ℝ) :
    (manifoldSpectrum Unit (Trivial Unit Unit) 0).structMap 1
      (unitInterval.sigmoid c, ManifoldSpace.point !₂[a]) = ManifoldSpace.point !₂[a, c] := by
  refine ManifoldSpace.ext (Set.ext fun y => mem_suspend_iff.trans ?_) fun _ _ _ => rfl
  change firstCoordinates y = !₂[a] ∧ y 1 = c ↔ y = !₂[a, c]
  refine ⟨fun ⟨h0, h1⟩ => ?_, fun h => h ▸ ⟨?_, rfl⟩⟩
  · ext i
    fin_cases i
    · exact congrArg (fun z : EuclideanSpace ℝ (Fin 1) => z 0) h0
    · exact h1
  · ext i
    fin_cases i
    rfl

end Published5.ManifoldSpectrumSanity
