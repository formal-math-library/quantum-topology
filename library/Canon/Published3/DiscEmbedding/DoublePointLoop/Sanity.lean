/-
Tests of `Published3.HasNullDoublePointLoops`: the choice of the path in the disc does not matter;
embedded discs and discs in simply connected spaces satisfy the condition, among them a generic disc
that crosses itself; a disc that runs once round a circle does not.
-/
import Canon.Published3.DiscEmbedding.DoublePointLoop
import Canon.Manifold.ImmersedSurface.Sanity
import Canon.Lemmas.Covering.Annulus

namespace Published3.DoublePointLoopSanity

open Metric
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] {f : EuclideanSpace ℝ (Fin 2) → M}

/-- The double point loops of a continuous disc exist. -/
theorem exists_loop (hf : ContinuousOn f (closedBall 0 1)) {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ closedBall 0 1) (hy : y ∈ closedBall 0 1) (h : f x = f y) : ∃ γ : Path (f x) (f x),
      ∀ t : unitInterval, γ t = f (AffineMap.lineMap x y (t : ℝ)) := by
  refine ⟨⟨⟨fun t => f (AffineMap.lineMap x y (t : ℝ)), ?_⟩, by simp, by simp [h]⟩, fun _ => rfl⟩
  refine hf.comp_continuous (by fun_prop) fun t => ?_
  exact (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).lineMap_mem hx hy t.2

/-- **The choice of the path does not matter.**  If the condition holds, then every path of the disc
between two points with the same image gives a null-homotopic loop. -/
theorem homotopic_refl_of_path (hf : ContinuousOn f (closedBall 0 1))
    (h : HasNullDoublePointLoops f) {x y : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1}
    (p : Path x y) (hxy : f x = f y) (γ : Path (f x) (f x)) (hγ : ∀ t, γ t = f (p t)) :
    γ.Homotopic (Path.refl _) := by
  obtain ⟨δ, hδ, h0⟩ := h x x.2 y y.2 hxy
  have hc := convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    hc.contractibleSpace ⟨x, x.2⟩
  let q : Path x y := ⟨⟨fun t => ⟨AffineMap.lineMap (x : EuclideanSpace ℝ (Fin 2)) y (t : ℝ),
    hc.lineMap_mem x.2 y.2 t.2⟩, by fun_prop⟩, by simp, by simp⟩
  have key : ∀ (b : M) (_ : f x = b) (P Q : Path (f x) b), P.Homotopic Q →
      (∀ t, γ t = P t) → (∀ t, δ t = Q t) → γ.Homotopic δ := by
    rintro _ rfl P Q hPQ hP hQ
    rwa [show γ = P from Path.ext (funext hP), show δ = Q from Path.ext (funext hQ)]
  exact (key _ hxy _ _ ((SimplyConnectedSpace.paths_homotopic p q).map ⟨_, hf.domRestrict⟩) hγ
    hδ).trans h0

/-- An embedded disc satisfies the condition. -/
theorem of_injOn (hf : Set.InjOn f (closedBall 0 1)) : HasNullDoublePointLoops f := by
  intro x hx y hy h
  obtain rfl := hf hx hy h
  exact ⟨Path.refl _, fun t => by simp, Path.Homotopic.refl _⟩

/-- In a simply connected space every disc satisfies the condition. -/
theorem of_simplyConnected [SimplyConnectedSpace M] (hf : ContinuousOn f (closedBall 0 1)) :
    HasNullDoublePointLoops f := by
  intro x hx y hy h
  obtain ⟨γ, hγ⟩ := exists_loop hf hx hy h
  exact ⟨γ, hγ, SimplyConnectedSpace.paths_homotopic _ _⟩

/-- Example.  The folded disc in the line has double point loops that are not constant, and they are
null-homotopic. -/
theorem hasNullDoublePointLoops_fold :
    HasNullDoublePointLoops fun u : EuclideanSpace ℝ (Fin 2) => u 0 ^ 2 :=
  of_simplyConnected (by fun_prop)

/-- Example.  A generic disc in the half-space that crosses itself satisfies the condition. -/
theorem exists_generic_not_injOn : ∃ f : EuclideanSpace ℝ (Fin 2) → EuclideanHalfSpace 4,
    Manifold.IsGenericDiscImmersion f ∧ ¬ Set.InjOn f (closedBall 0 1) ∧
      HasNullDoublePointLoops f := by
  have hc : Convex ℝ {x : EuclideanSpace ℝ (Fin 4) | 0 ≤ x 0} :=
    convex_halfSpace_ge (EuclideanSpace.proj (0 : Fin 4)).isLinear 0
  have : ContractibleSpace (EuclideanHalfSpace 4) := hc.contractibleSpace ⟨0, by simp⟩
  have h := Manifold.ImmersedSurfaceSanity.isGenericDiscImmersion_crossed
  refine ⟨_, h, fun hi => ?_, of_simplyConnected h.contMDiffOn.continuousOn⟩
  have h1 := @hi (.single 0 (1 / 2)) (by simp; norm_num) (.single 0 (-1 / 2)) (by simp; norm_num) ?_
  · have h2 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 0) h1
    norm_num at h2
  · refine congrArg (𝓡∂ 4).symm ?_
    ext i
    fin_cases i <;> simp [Manifold.HalfSpace.DiscExamples.crossedCoord] <;> norm_num

/-- Non-example.  The disc that runs once round the circle has an essential double point loop. -/
theorem not_hasNullDoublePointLoops_circle : ¬ HasNullDoublePointLoops
    fun u : EuclideanSpace ℝ (Fin 2) => ((u 0 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
  intro h
  have hn : ∀ a : ℝ, |a| = 1 → EuclideanSpace.single (0 : Fin 2) a ∈ closedBall 0 1 :=
    fun a ha => by simp [ha]
  have hxy : ((-1 / 2 : ℝ) : AddCircle (1 : ℝ)) = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
    rw [← AddCircle.coe_add_period (1 : ℝ) (-1 / 2)]
    norm_num
  obtain ⟨γ, hγ, h0⟩ := h (.single 0 (-1)) (hn _ (by simp)) (.single 0 1) (hn _ (by simp))
    (by simpa using hxy)
  have key : ∀ (a b : AddCircle (1 : ℝ)) (hab : b = a) (γ : Path a a), γ.Homotopic (Path.refl _) →
      (γ.cast hab hab).Homotopic (Path.refl _) := by
    rintro a _ rfl γ h
    exact h
  refine Separation.not_homotopic_refl_of_addCircle (θ := fun z => z + ((1 / 2 : ℝ) : AddCircle _))
    (by fun_prop) (c := fun t => ((t - 1 / 2 : ℝ) : AddCircle (1 : ℝ))) one_ne_zero (fun t => ?_)
    one_pos _ (fun t => ?_) (key _ _ ?_ γ h0)
  · rw [← AddCircle.coe_add]
    congr 1
    ring
  · refine (hγ t).trans (congrArg _ ?_)
    simp [AffineMap.lineMap_apply]
    ring
  · refine congrArg _ ?_
    simp
    norm_num

end Published3.DoublePointLoopSanity
