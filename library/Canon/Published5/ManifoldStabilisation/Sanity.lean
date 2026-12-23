import Canon.Published5.FlatManifold
import Canon.Published5.ManifoldStabilisation

/-!
# Tests for the stabilisation of the spaces of structured manifolds

* The stabilised manifold is `M × {0}`, its tangent vectors are those of `M` with last coordinate
  zero, and its structure has the same values. So stabilisation is injective.
* On a manifold of `ψ_E(N, k)` the projection to the first `k` coordinates is proper, as the source
  says. The manifolds of `ψ_E(N, 0)` are compact, and `ψ_E(N, N)` holds all closed manifolds.
* Examples: the framed line is a long manifold, in the line and in the plane, and not one of the
  compact manifolds. A point of the plane is a long manifold when its second coordinate lies in
  `(-1, 1)`.
-/

namespace Published5.StabilisationSanity

open Bundle HigherBord Set

section Structure

variable {X : Type} {F : Type} {E : X → Type} [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {d N k : ℕ}
  {M : ManifoldSpace F E d (EuclideanSpace ℝ (Fin N))}

/-- The vector of `ℝ^N` of the first `N` coordinates of a vector of `ℝ^(N+1)`. -/
def firstCoordinates (y : EuclideanSpace ℝ (Fin (N + 1))) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i => y i.castSucc

/-- A vector with last coordinate zero comes from its first coordinates. -/
theorem addLast_firstCoordinates {y : EuclideanSpace ℝ (Fin (N + 1))} (hy : y (Fin.last N) = 0) :
    addLast N (firstCoordinates y) = y := by
  ext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · exact (addLast_last N _).trans hy.symm
  · exact addLast_castSucc N _ i

/-- The points of the stabilised manifold are those of `M`, with last coordinate zero. -/
theorem mem_stabilise_iff {y : EuclideanSpace ℝ (Fin (N + 1))} :
    y ∈ (stabilise F E d N M).manifold.1 ↔
      firstCoordinates y ∈ M.manifold.1 ∧ y (Fin.last N) = 0 := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨?_, addLast_last N x⟩
    rwa [show firstCoordinates (addLast N x) = x from dropLast_addLast N x]
  · rintro ⟨hx, hy⟩
    exact ⟨_, hx, addLast_firstCoordinates hy⟩

/-- The tangent vectors of the stabilised manifold are those of `M`, with last coordinates zero. -/
theorem mem_tangentVectors_stabilise_iff
    {q : EuclideanSpace ℝ (Fin (N + 1)) × EuclideanSpace ℝ (Fin (N + 1))} :
    q ∈ tangentVectors (stabilise F E d N M).manifold.1 ↔
      (firstCoordinates q.1, firstCoordinates q.2) ∈ tangentVectors M.manifold.1 ∧
        q.1 (Fin.last N) = 0 ∧ q.2 (Fin.last N) = 0 := by
  constructor
  · intro hq
    obtain ⟨h, h1, h2⟩ :=
      ManifoldSpace.mem_tangentVectors_of_push (dropLast_addLast N) M.manifold hq
    exact ⟨h, h1 ▸ addLast_last N _, h2 ▸ addLast_last N _⟩
  · rintro ⟨h, h1, h2⟩
    refine ⟨mem_stabilise_iff.2 ⟨h.1, h1⟩, ?_⟩
    change q.2 ∈ tangentSpace (addLast N '' M.manifold.1) q.1
    rw [← addLast_firstCoordinates h1, tangentSpace_image M.manifold.2.2.2 _
      (dropLast_addLast N).injective h.1]
    exact ⟨_, h.2, addLast_firstCoordinates h2⟩

/-- The structure of the stabilised manifold has the values of the structure of `M`. -/
theorem stabilise_toFun (q : tangentVectors (stabilise F E d N M).manifold.1)
    (h : (firstCoordinates q.1.1, firstCoordinates q.1.2) ∈ tangentVectors M.manifold.1) :
    (stabilise F E d N M).toFun q = M.toFun ⟨_, h⟩ :=
  rfl

/-- Equal structured manifolds have equal structures. -/
theorem toFun_congr {M M' : ManifoldSpace F E d (EuclideanSpace ℝ (Fin N))} (h : M = M')
    (q : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) (hM : q ∈ tangentVectors M.manifold.1)
    (hM' : q ∈ tangentVectors M'.manifold.1) : M.toFun ⟨q, hM⟩ = M'.toFun ⟨q, hM'⟩ := by
  subst h
  rfl

/-- Stabilisation is injective: a structured manifold can be recovered from its stabilisation. -/
theorem stabilise_injective : Function.Injective (stabilise F E d N) := by
  intro M M' h
  have hm : ∀ x, x ∈ M.manifold.1 ↔ x ∈ M'.manifold.1 := fun x => by
    have h1 := mem_stabilise_iff (M := M) (y := addLast N x)
    have h2 := mem_stabilise_iff (M := M') (y := addLast N x)
    rw [show firstCoordinates (addLast N x) = x from dropLast_addLast N x] at h1 h2
    rw [h] at h1
    simpa using h1.symm.trans h2
  refine ManifoldSpace.ext (Set.ext hm) fun q hM hM' => ?_
  have hq : (firstCoordinates (addLast N q.1), firstCoordinates (addLast N q.2)) = q :=
    Prod.ext (dropLast_addLast N q.1) (dropLast_addLast N q.2)
  have h3 := toFun_congr h (addLast N q.1, addLast N q.2)
    (mem_tangentVectors_stabilise_iff.2 ⟨by rwa [hq], addLast_last N _, addLast_last N _⟩)
    (mem_tangentVectors_stabilise_iff.2 ⟨by rwa [hq], addLast_last N _, addLast_last N _⟩)
  rw [stabilise_toFun _ (by rwa [hq]), stabilise_toFun _ (by rwa [hq])] at h3
  simpa only [hq] using h3

/-- The projection of a manifold of `ψ_E(N, k)` to the first `k` coordinates is proper. -/
theorem isProperMap_of_mem_longManifolds (hk : k ≤ N) (hM : M ∈ longManifolds F E d N k) :
    IsProperMap fun (x : M.manifold.1) (i : Fin k) => x.1 (i.castLE hk) := by
  have hc : IsClosed M.manifold.1 :=
    closure_subset_iff_isClosed.1 (by simpa using M.manifold.2.2.1)
  have hp : Continuous fun (x : M.manifold.1) (i : Fin k) => x.1 (i.castLE hk) := by fun_prop
  refine isProperMap_iff_isCompact_preimage.2 ⟨hp, fun K hK => ?_⟩
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  have hB : IsCompact (WithLp.toLp 2 '' pi univ fun _ : Fin N => Icc (-max R 1) (max R 1)) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)
  refine (hc.isClosedEmbedding_subtypeVal.isCompact_preimage hB).of_isClosed_subset
    (hK.isClosed.preimage hp) fun x hx => ⟨x.1.ofLp, fun i _ => abs_le.1 ?_, rfl⟩
  by_cases hi : k ≤ i
  · exact (hM x x.2 i hi).le.trans (le_max_right _ _)
  · exact ((norm_le_pi_norm _ ⟨i, not_le.1 hi⟩).trans (hR _ hx)).trans (le_max_left _ _)

/-- The manifolds bounded in all directions are compact. -/
theorem isCompact_of_mem_longManifolds (hM : M ∈ longManifolds F E d N 0) :
    IsCompact M.manifold.1 := by
  have h := (isProperMap_of_mem_longManifolds N.zero_le hM).isCompact_preimage isCompact_univ
  rw [preimage_univ, ← isCompact_iff_isCompact_univ] at h
  exact h

/-- A manifold that is long in `k` directions is so in more. -/
theorem longManifolds_mono {l : ℕ} (h : k ≤ l) :
    longManifolds F E d N k ⊆ longManifolds F E d N l :=
  fun _ hM x hx i hi => hM x hx i (h.trans hi)

/-- All closed manifolds are long in `N` directions. -/
theorem longManifolds_self : longManifolds F E d N N = univ :=
  eq_univ_of_forall fun _ _ _ i hi => (i.2.not_ge hi).elim

/-- A manifold is long in `k` directions when its stabilisation is. -/
theorem stabilise_mem_longManifolds_iff :
    stabilise F E d N M ∈ longManifolds F E d (N + 1) k ↔ M ∈ longManifolds F E d N k := by
  refine ⟨fun h x hx i hi => ?_, stabilise_mem_longManifolds⟩
  have h1 := h _ (mem_image_of_mem (addLast N) hx) i.castSucc hi
  rwa [addLast_castSucc] at h1

/-- The stabilisation of long manifolds is that of closed manifolds. -/
theorem coe_stabiliseLong (M : longManifolds F E d N k) :
    (stabiliseLong F E d N k M : ManifoldSpace F E d (EuclideanSpace ℝ (Fin (N + 1)))) =
      stabilise F E d N M :=
  rfl

end Structure

/-! ### Examples -/

/-- The point `a` of the line goes to the point `(a, 0)` of the plane. -/
theorem stabilise_point (a : ℝ) :
    stabilise Unit (Trivial Unit Unit) 0 1 (.point !₂[a]) = .point !₂[a, 0] := by
  refine ManifoldSpace.ext (Set.ext fun y => mem_stabilise_iff.trans ?_) fun _ _ _ => rfl
  change firstCoordinates y = !₂[a] ∧ y 1 = 0 ↔ y = !₂[a, 0]
  refine ⟨fun ⟨h0, h1⟩ => ?_, fun h => h ▸ ⟨?_, rfl⟩⟩
  · ext i
    fin_cases i
    · exact congrArg (fun z : EuclideanSpace ℝ (Fin 1) => z 0) h0
    · exact h1
  · ext i
    fin_cases i
    rfl

/-- The framing of the axis `ℝ × {0}` of the plane sends the tangent vector `(c, 0)` to `c`. -/
theorem stabilise_flat_toFun (q : tangentVectors (stabilise _ _ 1 1 (.flat 1)).manifold.1) :
    ((stabilise _ _ 1 1 (.flat 1)).toFun q).2 0 = q.1.2 0 :=
  rfl

/-- The framed space `ℝ^n` is long in `n` directions and not in fewer. -/
theorem flat_mem_longManifolds_iff {n k : ℕ} :
    ManifoldSpace.flat n ∈ longManifolds _ _ n n k ↔ n ≤ k := by
  refine ⟨fun h => ?_, fun h _ _ i hi => ?_⟩
  · by_contra hk
    simpa using h (EuclideanSpace.single ⟨k, not_le.1 hk⟩ 1) (mem_univ _) ⟨k, not_le.1 hk⟩ le_rfl
  · exact absurd (h.trans hi) i.2.not_ge

/-- The axis `ℝ × {0}` of the plane is a long manifold and not a compact one. -/
theorem stabilise_flat_mem_longManifolds :
    stabilise _ _ 1 1 (.flat 1) ∈ longManifolds _ _ 1 2 1 ∧
      stabilise _ _ 1 1 (.flat 1) ∉ longManifolds _ _ 1 2 0 := by
  rw [stabilise_mem_longManifolds_iff, stabilise_mem_longManifolds_iff,
    flat_mem_longManifolds_iff, flat_mem_longManifolds_iff]
  omega

/-- As a long manifold, the line goes to the axis `ℝ × {0}` of the plane. -/
theorem mem_stabiliseLong_flat (h : ManifoldSpace.flat 1 ∈ longManifolds _ _ 1 1 1) (c : ℝ) :
    !₂[c, 0] ∈ (stabiliseLong _ _ 1 1 1 ⟨_, h⟩).1.manifold.1 :=
  mem_stabilise_iff.2 ⟨mem_univ _, rfl⟩

/-- Only the coordinates after the first `k` are bounded, by `1`, which they do not reach. -/
theorem point_mem_longManifolds : ManifoldSpace.point !₂[(5 : ℝ), 1 / 2] ∈ longManifolds _ _ 0 2 1 ∧
    ManifoldSpace.point !₂[(1 / 2 : ℝ), 1] ∉ longManifolds _ _ 0 2 1 ∧
    ManifoldSpace.point !₂[(5 : ℝ), 1 / 2] ∉ longManifolds _ _ 0 2 0 := by
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · rintro _ rfl i hi
    fin_cases i
    · simp at hi
    · norm_num [abs_of_pos]
  · simpa using h _ rfl 1 le_rfl
  · have h1 := h _ rfl 0 le_rfl
    norm_num at h1

end Published5.StabilisationSanity
