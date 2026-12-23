import Canon.Published5.ManifoldSequences
import Canon.Published5.ScanningMap

/-!
# Scanning of long manifolds

A manifold in `ℝ^k × (-1, 1)^q` is seen from no point that is far out along the last `q` axes. Its
views from the points of these axes thus form a `q`-fold loop in the space of all manifolds in
`ℝ^(k+q)` that are closed as subsets. This is the scanning map for the scanning exponential
`e(m, v) = m + v`. It commutes with stabilisation, so that there is a map of sequences.

## Main definitions

* `Published5.scanVector k q t`: the vector by which the manifold is moved in the view at the point
  `t` of the cube.
* `Published5.scanView M t`: the view of `M` at `t`.
* `Published5.scanLong F E d k q`: the scanning map `ψ_E(k+q, k) → Ω^q Ψ_E(ℝ^(k+q))`.
* `Published5.longToClosed F E d`: the scanning maps as a map of sequences.
-/

open Bundle CategoryTheory CobordismProgram Filter HigherBord Set Topology
open scoped ContDiff Manifold unitInterval

noncomputable section

namespace Published5

/-! ### The vectors by which a manifold is moved -/

/-- The embedding of `ℝ^q` in `ℝ^(k+q)` as the last `q` axes in the reverse order: the new axis is
the last one in `ℝ^(k+q)` and belongs to the first coordinate of a loop. -/
def scanAxes (k q : ℕ) : EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin (k + q)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (Fin.append (fun _ => 0) fun j => x j.rev)
      map_add' := fun x y => by
        ext i
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
      map_smul' := fun c x => by
        ext i
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp }

theorem scanAxes_castAdd {k q : ℕ} (x : EuclideanSpace ℝ (Fin q)) (i : Fin k) :
    scanAxes k q x (Fin.castAdd q i) = 0 := by
  simp [scanAxes]

theorem scanAxes_natAdd {k q : ℕ} (x : EuclideanSpace ℝ (Fin q)) (j : Fin q) :
    scanAxes k q x (Fin.natAdd k j) = x j.rev := by
  simp [scanAxes]

theorem scanAxes_injective (k q : ℕ) : Function.Injective (scanAxes k q) := fun x y h => by
  ext j
  have := congrFun (congrArg WithLp.ofLp h) (Fin.natAdd k j.rev)
  rwa [scanAxes_natAdd, scanAxes_natAdd, Fin.rev_rev] at this

/-- The first coordinate of a loop moves along the last axis. -/
theorem scanAxes_succ {k q : ℕ} (x : EuclideanSpace ℝ (Fin (q + 1))) :
    scanAxes k (q + 1) x = addLast (k + q) (scanAxes k q (WithLp.toLp 2 fun i => x i.succ)) +
      EuclideanSpace.single (Fin.last (k + q)) (x 0) := by
  ext i
  refine Fin.lastCases (n := k + q) ?_ (fun i => ?_) i
  · change scanAxes k (q + 1) x (Fin.natAdd k (Fin.last q)) = addLast _ _ (Fin.last _) + _
    rw [scanAxes_natAdd, addLast_last]
    simp
  · change _ = addLast _ _ i.castSucc + EuclideanSpace.single (Fin.last (k + q)) (x 0) i.castSucc
    rw [addLast_castSucc, PiLp.single_apply, if_neg (Fin.castSucc_lt_last i).ne, add_zero]
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [scanAxes_castAdd]
      exact scanAxes_castAdd x i
    · rw [scanAxes_natAdd]
      refine (scanAxes_natAdd x j.castSucc).trans ?_
      rw [Fin.rev_castSucc]

/-- The point of the open cube `(0, 1)^q` with the coordinates `sigmoid (x i)`. -/
def cubePoint (q : ℕ) (x : EuclideanSpace ℝ (Fin q)) : Fin q → I :=
  fun i => unitInterval.sigmoid (x i)

theorem isOpenEmbedding_cubePoint (q : ℕ) : IsOpenEmbedding (cubePoint q) := by
  have h : IsOpenEmbedding unitInterval.sigmoid :=
    ⟨isEmbedding_sigmoid, by rw [unitInterval.range_sigmoid]; exact isOpen_Ioo⟩
  exact (IsOpenEmbedding.piMap fun _ : Fin q => h).comp
    (PiLp.homeomorph 2 fun _ : Fin q => ℝ).isOpenEmbedding

/-- The vector by which scanning moves a manifold at a point of the cube `[0, 1]^q`: at the point
with the coordinates `sigmoid (x i)` the vector of the last `q` axes of `ℝ^(k+q)` given by `x`, and
`∞` on the boundary of the cube. -/
def scanVector (k q : ℕ) (t : Fin q → I) : OnePoint (EuclideanSpace ℝ (Fin (k + q))) :=
  (collapse (cubePoint q) t).map (scanAxes k q)

theorem continuous_scanVector (k q : ℕ) : Continuous (scanVector k q) := by
  refine (OnePoint.continuous_map (scanAxes k q).continuous ?_).comp
    (continuous_collapse (isOpenEmbedding_cubePoint q))
  rw [coclosedCompact_eq_cocompact, coclosedCompact_eq_cocompact]
  exact (LinearMap.isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot.2 (scanAxes_injective k q))).tendsto_cocompact

theorem scanVector_cubePoint {k q : ℕ} (x : EuclideanSpace ℝ (Fin q)) :
    scanVector k q (cubePoint q x) = scanAxes k q x :=
  congrArg (OnePoint.map _) (collapse_apply (isOpenEmbedding_cubePoint q).injective x)

theorem scanVector_of_notMem {k q : ℕ} {t : Fin q → I} (ht : t ∉ range (cubePoint q)) :
    scanVector k q t = .infty :=
  congrArg (OnePoint.map _) (collapse_of_notMem ht)

theorem scanVector_of_mem_boundary {k q : ℕ} {t : Fin q → I} (ht : t ∈ Cube.boundary (Fin q)) :
    scanVector k q t = .infty := by
  refine scanVector_of_notMem ?_
  rintro ⟨x, rfl⟩
  obtain ⟨i, hi⟩ := ht
  have h : unitInterval.sigmoid (x i) ∈ Ioo 0 1 := by
    rw [← unitInterval.range_sigmoid]
    exact mem_range_self _
  exact hi.elim h.1.ne' h.2.ne

variable {X : Type} {F : Type} {E : X → Type} [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {d k q : ℕ}

/-! ### Scanning -/

/-- The translates along the last `q` axes of the manifolds bounded by `r` in these directions leave
each compact set, uniformly in the manifold, as the vector goes to infinity. -/
theorem eventually_disjoint_translate {K : Set (EuclideanSpace ℝ (Fin (k + q)))} (hK : IsCompact K)
    (r : ℝ) : ∀ᶠ a in 𝓝 (.infty : OnePoint (EuclideanSpace ℝ (Fin q))),
      ∀ M : ManifoldSpace F E d (EuclideanSpace ℝ (Fin (k + q))),
        (∀ x ∈ M.manifold.1, ∀ j : Fin q, |x (Fin.natAdd k j)| ≤ r) →
          Disjoint (M.translate (a.map (scanAxes k q))).manifold.1 K := by
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  have hC : IsCompact (WithLp.toLp 2 '' Set.pi univ fun _ : Fin q => Icc (-(R + r)) (R + r)) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)
  filter_upwards [(OnePoint.isOpen_compl_image_coe.2 ⟨hC.isClosed, hC⟩).mem_nhds
    (mem_compl OnePoint.infty_notMem_image_coe)] with a ha M hM
  refine Set.disjoint_left.2 fun y hy hyK => ?_
  cases a with
  | infty => exact hy
  | coe x =>
    refine ha ⟨x, ⟨WithLp.ofLp x, fun j _ => abs_le.1 ?_, rfl⟩, rfl⟩
    have h1 : |y (Fin.natAdd k j.rev) - x j| ≤ r := by
      have := hM _ hy j.rev
      rwa [PiLp.sub_apply, scanAxes_natAdd, Fin.rev_rev] at this
    have h2 : |y (Fin.natAdd k j.rev)| ≤ R := (PiLp.norm_apply_le y _).trans (hR y hyK)
    have h3 := abs_sub_abs_le_abs_sub (x j) (y (Fin.natAdd k j.rev))
    rw [abs_sub_comm] at h3
    linarith

/-- The translates of a continuous family of manifolds, uniformly bounded in the last `q`
directions, by the vectors of the cube form a continuous family. -/
theorem continuous_translate_scanVector {P : Type*} [TopologicalSpace P]
    {m : P → ManifoldSpace F E d (EuclideanSpace ℝ (Fin (k + q)))} (hm : Continuous m) {r : ℝ}
    (hr : ∀ p, ∀ x ∈ (m p).manifold.1, ∀ j : Fin q, |x (Fin.natAdd k j)| ≤ r) :
    Continuous fun p : P × (Fin q → I) => (m p.1).translate (scanVector k q p.2) := by
  refine ManifoldSpace.continuous_translate ((continuous_scanVector k q).comp continuous_snd)
    (hm.comp continuous_fst) fun p hp K hK => ?_
  have hinf : collapse (cubePoint q) p.2 = .infty := by
    change OnePoint.map _ _ = _ at hp
    generalize collapse (cubePoint q) p.2 = a at hp
    cases a with
    | infty => rfl
    | coe c => exact (OnePoint.coe_ne_infty _ hp).elim
  have h := eventually_disjoint_translate (F := F) (E := E) (d := d) hK r
  rw [← hinf] at h
  exact (((continuous_collapse (isOpenEmbedding_cubePoint q)).comp
    continuous_snd).continuousAt.eventually h).mono fun p' hp' => hp' _ (hr p'.1)

/-- The manifolds that are long in `k` directions are bounded in the others. -/
theorem abs_le_one_of_mem_longManifolds
    (M : longManifolds F E d (k + q) k) : ∀ x ∈ M.1.manifold.1, ∀ j : Fin q,
      |x (Fin.natAdd k j)| ≤ 1 :=
  fun x hx j => (M.2 x hx (Fin.natAdd k j) (by simp)).le

/-- The view from the point `m` for the scanning exponential `e(m, v) = m + v` is the translate by
`-m`. -/
theorem scan_translation {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (M : ManifoldSpace F E d V) (h : M.manifold.1 ⊆ interior (range 𝓘(ℝ, V))) (m : V) :
    scan (.translation V) (⟨M, h⟩, m) = M.translate (-m : V) := by
  have hm : m ∈ 𝓘(ℝ, V).interior V := by simp [ModelWithCorners.interior_eq_univ]
  refine (dif_pos hm).trans (ManifoldSpace.ext (Set.ext fun v => ?_) fun q hq hq' => ?_)
  · change m + v ∈ M.manifold.1 ↔ v - -m ∈ M.manifold.1
    rw [sub_neg_eq_add, add_comm]
  · refine congrArg M.toFun (Subtype.ext (Prod.ext ?_ ?_))
    · exact (add_comm m q.1).trans (sub_neg_eq_add q.1 m).symm
    · change fderiv ℝ (fun v : V => m + v) q.1 q.2 = q.2
      rw [fderiv_const_add, fderiv_fun_id]
      rfl

/-- The view of a manifold in `ℝ^(k+q)` at a point of the cube `[0, 1]^q`, for the scanning
exponential `e(m, v) = m + v`: at the point with the coordinates `sigmoid (x i)` the view from the
point `-x` of the last `q` axes, and on the boundary of the cube the empty manifold. -/
def scanView (M : ManifoldSpace F E d (EuclideanSpace ℝ (Fin (k + q)))) (t : Fin q → I) :
    ManifoldSpace F E d (EuclideanSpace ℝ (Fin (k + q))) :=
  (scanVector k q t).elim .empty fun x => scan (.translation _) (⟨M, by simp⟩, -x)

/-- The views are the translates by the vectors of the cube. -/
theorem scanView_eq_translate (M : ManifoldSpace F E d (EuclideanSpace ℝ (Fin (k + q))))
    (t : Fin q → I) : scanView M t = M.translate (scanVector k q t) := by
  rw [scanView]
  cases scanVector k q t with
  | infty => rfl
  | coe x => exact (scan_translation M _ _).trans (by rw [neg_neg])

/-- On the boundary of the cube nothing is seen. -/
theorem scanView_of_mem_boundary (M : ManifoldSpace F E d (EuclideanSpace ℝ (Fin (k + q))))
    {t : Fin q → I} (ht : t ∈ Cube.boundary (Fin q)) : scanView M t = .empty := by
  rw [scanView, scanVector_of_mem_boundary ht]
  rfl

variable (F E d k q) in
/-- The scanning map `ψ_E(k+q, k) → Ω^q Ψ_E(ℝ^(k+q))`: it sends a manifold that is long in `k`
directions to the loop of its views from the points of the last `q` axes. -/
def scanLong : C(longManifolds F E d (k + q) k, GenLoop (Fin q)
    (ManifoldSpace F E d (EuclideanSpace ℝ (Fin (k + q)))) .empty) :=
  have h : Continuous fun p : longManifolds F E d (k + q) k × (Fin q → I) => scanView p.1.1 p.2 :=
    (continuous_translate_scanVector continuous_subtype_val abs_le_one_of_mem_longManifolds).congr
      fun _ => (scanView_eq_translate _ _).symm
  ⟨fun M => ⟨⟨scanView M.1, h.comp (.prodMk_right M)⟩, fun _ => scanView_of_mem_boundary M.1⟩,
    (ContinuousMap.continuous_of_continuous_uncurry _ h).subtype_mk _⟩

/-- Moving a manifold, adding a coordinate and moving along it is one translation. -/
theorem translate_stabilise_translate {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) (c : ℝ)
    (M : ManifoldSpace F E d (EuclideanSpace ℝ (Fin N))) :
    (stabilise F E d N (M.translate v)).translate (lastAxis N c) =
      (stabilise F E d N M).translate
        (addLast N v + EuclideanSpace.single (Fin.last N) c : EuclideanSpace ℝ (Fin (N + 1))) := by
  refine ManifoldSpace.ext ?_ fun p hp hp' => ?_
  · ext y
    constructor
    · rintro ⟨x, hx, hxy⟩
      refine ⟨x - v, hx, ?_⟩
      change addLast N (x - v) = y - (_ + _)
      rw [map_sub, hxy]
      change y - _ - _ = _
      abel
    · rintro ⟨x, hx, hxy⟩
      refine ⟨x + v, ?_, ?_⟩
      · change x + v - v ∈ M.manifold.1
        rwa [add_sub_cancel_right]
      · change addLast N (x + v) = y - _
        rw [map_add, hxy]
        change y - (_ + _) + _ = _
        abel
  · refine congrArg M.toFun (Subtype.ext (Prod.ext ?_ rfl))
    change dropLast N (p.1 - _) - v = dropLast N (p.1 - (_ + _))
    rw [map_sub, map_sub, map_add, dropLast_addLast]
    abel

/-- The structure maps of the spectrum of spaces of manifolds take the translates of a manifold to
the translates of its stabilisation. -/
theorem suspendManifold_translate_scanVector
    (M : ManifoldSpace F E d (EuclideanSpace ℝ (Fin (k + q)))) (y : Fin (q + 1) → I) :
    suspendManifold F E d (k + q) (y 0, M.translate (scanVector k q fun i => y i.succ)) =
      (stabilise F E d (k + q) M).translate (scanVector k (q + 1) y) := by
  change (stabilise F E d (k + q) (M.translate (scanVector k q fun i => y i.succ))).translate
    (lastAxis (k + q) (loopCoordinate (y 0))) = _
  by_cases hy : y ∈ range (cubePoint (q + 1))
  · obtain ⟨x, rfl⟩ := hy
    have h : (fun i : Fin q => cubePoint (q + 1) x i.succ) =
        cubePoint q (WithLp.toLp 2 fun i => x i.succ) := rfl
    rw [h, scanVector_cubePoint, scanVector_cubePoint, cubePoint, loopCoordinate_sigmoid,
      translate_stabilise_translate, scanAxes_succ]
  · rw [scanVector_of_notMem hy]
    by_cases h0 : y 0 ∈ range unitInterval.sigmoid
    · have h1 : (fun i : Fin q => y i.succ) ∉ range (cubePoint q) := by
        rintro ⟨x, hx⟩
        obtain ⟨c, hc⟩ := h0
        exact hy ⟨WithLp.toLp 2 (Fin.cons c fun i => x i),
          funext fun i => Fin.cases hc (fun i => congrFun hx i) i⟩
      rw [scanVector_of_notMem h1]
      exact (manifoldSpectrum F E d).structMap_base (k + q) (y 0)
    · have hl : loopCoordinate (y 0) = .infty := collapse_of_notMem h0
      rw [hl]
      rfl

/-- The structure maps of the spectrum of spaces of manifolds take the views of a manifold to the
views of its stabilisation. -/
theorem suspendManifold_scanView (M : ManifoldSpace F E d (EuclideanSpace ℝ (Fin (k + q))))
    (y : Fin (q + 1) → I) :
    suspendManifold F E d (k + q) (y 0, scanView M fun i => y i.succ) =
      scanView (k := k) (q := q + 1) (stabilise F E d (k + q) M) y := by
  rw [scanView_eq_translate, suspendManifold_translate_scanVector]
  exact (scanView_eq_translate (k := k) (q := q + 1) _ y).symm

/-- Scanning commutes with stabilisation. -/
theorem suspendLoop_scanLong (M : longManifolds F E d (k + q) k) :
    (spectrumShift (manifoldSpectrum F E d) k).suspendLoop q q (scanLong F E d k q M) =
      scanLong F E d k (q + 1) (stabiliseLong F E d (k + q) k M) :=
  GenLoop.ext _ _ fun y => suspendManifold_scanView M.1 y

variable (F E d)

/-- The **scanning maps as a map of sequences**, from the spaces of long manifolds to the loop
spaces of the spaces of all manifolds that are closed as subsets, compact or not: they commute with
stabilisation.

See more: S. Galatius and O. Randal-Williams, Monoids of moduli spaces of manifolds, the scanning maps
See more: schommer-pries-invertible-tft p.24
See more: bokstedt-madsen-cobordism-category-waldhausen p.10
Convention: scanned are the manifolds of ℝ × (-1,1)^q, for e(m,v) = m + v on ℝ^(1+q), which has no boundary: from m one sees M - m, and nothing far out. The point t of the cube stands for the m with t_i = 1/(1+exp(m_i)), the last axis first. The maps are those of singular sets; that they commute with the connecting maps is proved. -/
def longToClosed : longSeq F E d ⟶ closedSeq F E d :=
  NatTrans.ofSequence (fun q => TopCat.toSSet.map (TopCat.ofHom (scanLong F E d 1 q))) fun q => by
    simp only [longSeq, closedSeq, loopSystem]
    rw [Functor.ofSequence_map_homOfLE_succ, Functor.ofSequence_map_homOfLE_succ]
    refine (Functor.map_comp _ _ _).symm.trans (Eq.trans (congrArg _ ?_) (Functor.map_comp _ _ _))
    exact ConcreteCategory.hom_ext _ _ fun M => (suspendLoop_scanLong M).symm

end Published5
