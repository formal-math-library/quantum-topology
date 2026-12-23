import Canon.Tangle.Higher.Stabilisation
import Canon.Tangle.Higher.Empty
import Canon.Lemmas.Tangle.Higher.Configuration
import Canon.Lemmas.Tangle.Higher.Juxtapose
import Canon.Lemmas.Tangle.Higher.PointIntervals
import Canon.Lemmas.Tangle.Higher.PointStabilisation

/-!
# Tests for the stabilisation of framed tangles

For the functor between the `(∞, k)`-categories:

* The intervals are kept, the manifold lies in the hyperplane of vanishing last coordinate and
  each plane of the framing is the old one with that coordinate line.
* The framed point goes to the framed point of one codimension more, and the empty tangle to the
  empty tangle.
* A finite configuration of points of `ℝ^m` goes to the same configuration in `ℝ^m × 0`.
* Two steps give the inclusion of the first coordinates of `ℝ^(m+2)`.
* Distinct tangles stay distinct, and the point moved off the hyperplane is in no image.

For the map of deloopings:

* The old directions keep their ends and the new one runs from `-3` to `3` around `0`.
* Point, empty tangle, configurations, planes and injectivity, as for the functor; the plane `P` of
  the framed point becomes `P ⊕ ℝu`; the point at height `1 / 2` of the new coordinate is in no
  image.
* At a level with `⦋0⦌` in the new direction every tangle of the target is empty, so the levels
  with `⦋1⦌` there are its loops.
* A delooped tangle and a tangle in `ℝ^m × ℝ^k` with the same points and planes go to tangles with
  the same points and planes: the two maps are induced by one inclusion.
-/

namespace HigherTangle

namespace StabilisationSanity

open CategoryTheory Opposite Simplicial HigherBord HigherCat

variable {m k : ℕ} {K : Fin (m + k) → SimplexCategory} {l : ℕ}

/-- The stabilised simplex at the level `K`. -/
noncomputable abbrev deloopStab (σ : TangSimplex 0 m k (fun i => (K i).len) l) :
    TangSimplex 0 (m + 1) k (fun i => (((insertIndex m k).obj K) i).len) l :=
  ((Tang.stabilisationDelooped m k).app (op K)).app (op ⦋l⦌) σ

/-- A level of `Tang 0 (m + 1) k` with `⦋0⦌` in the new direction holds only empty tangles: the
ends of a `1`-cell in that direction are trivial, so the levels with `⦋1⦌` there are the loops. -/
theorem target_ends_empty {K' : Fin (m + 1 + k) → SimplexCategory}
    (h : K' (newCoord m k) = ⦋0⦌)
    (σ : TangSimplex 0 (m + 1) k (fun i => (K' i).len) l) : σ.M = ∅ :=
  σ.M_eq_empty (newCoord m k) (by simp [newCoord]) (by simp [h])

/-- The old directions keep their outer end points. -/
theorem deloopStab_old_ends (σ : TangSimplex 0 m k (fun i => (K i).len) l) (j : Fin (m + k))
    (s : ExtSimplex l) :
    ((deloopStab σ).I (skipNew m k j)).a 0 s = (σ.I j).a 0 s ∧
      ((deloopStab σ).I (skipNew m k j)).b (Fin.last _) s = (σ.I j).b (Fin.last _) s :=
  insertAux_ends K σ.I (insertSlot_skipNew j) s

/-- The new direction runs from `-3` to `3`, and none of its intervals contains `0`. -/
theorem deloopStab_new_ends (σ : TangSimplex 0 m k (fun i => (K i).len) l) (s : ExtSimplex l) :
    ((deloopStab σ).I (newCoord m k)).a 0 s = -3 ∧
      ((deloopStab σ).I (newCoord m k)).b (Fin.last _) s = 3 ∧
      ∀ c, ¬ (((deloopStab σ).I (newCoord m k)).a c s ≤ 0 ∧
        0 ≤ ((deloopStab σ).I (newCoord m k)).b c s) :=
  ⟨(insertAux_ends_none K σ.I insertSlot_newCoord s).1,
    (insertAux_ends_none K σ.I insertSlot_newCoord s).2,
    fun c => not_zero_mem_insertAux K σ.I insertSlot_newCoord c s⟩

/-- The framed point goes to the points whose first `m + 1` coordinates vanish, over the old
box: the framed point of one codimension more. -/
theorem deloopStab_point_M :
    (deloopStab (TangSimplex.point 0 m k (fun i => (K i).len) l)).M =
      {x | (∀ b : Fin (m + 1), x.2.1 (Fin.castAdd k b) = 0) ∧
        ((fun j => x.2.1 (skipNew m k j)), x.2.2) ∈
          boxFamily (k := fun i => (K i).len) fun _ => standardIntervals _ l} := by
  ext x
  refine ⟨fun ⟨⟨_, h2, h3⟩, h0⟩ => ⟨fun b => ?_, h3⟩,
    fun ⟨h, h3⟩ => ⟨⟨Subsingleton.elim _ _, fun b => ?_, h3⟩, h (Fin.last m)⟩⟩
  · induction b using Fin.lastCases with
    | last => exact h0
    | cast b =>
      have := h2 b
      simpa [dropNew, skipNew] using this
  · simpa [dropNew, skipNew] using h b.castSucc

/-- The framed point goes to the framed point, with its intervals and its framing: stabilisation
is a map of pointed spaces for the generating object. -/
theorem deloopStab_point :
    deloopStab (TangSimplex.point 0 m k (fun i => (K i).len) l) =
      TangSimplex.point 0 (m + 1) k (fun i => (((insertIndex m k).obj K) i).len) l :=
  TangSimplex.insertCoord_point K

/-- An empty tangle goes to the empty tangle over the new intervals. -/
theorem deloopStab_empty (I : ∀ i, IntSimplex (K i).len l) :
    deloopStab (TangSimplex.empty 0 (k := fun i => (K i).len) I) =
      TangSimplex.empty 0 (insertIntervals K I) := by
  refine TangSimplex.ext_framing (PBordSimplex.ext rfl ?_) fun s v hv hv' t => hv'.elim
  ext x
  exact ⟨fun h => h.1.elim, fun h => h.elim⟩

/-- A vector lies in a plane of the stabilised framing exactly when, without its new coordinate,
it lies in the old plane; in particular every plane contains the new coordinate line. -/
theorem deloopStab_mem_plane_iff (σ : TangSimplex 0 m k (fun i => (K i).len) l) (s : ExtSimplex l)
    (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (m + 1 + k))) (hv : v ∈ fibre (deloopStab σ).M s)
    (hv' : dropNewVec 0 m k v ∈ fibre σ.M s) (t : unitInterval)
    (w : EuclideanSpace ℝ (Fin 0 ⊕ Fin (m + 1 + k))) :
    w ∈ (((deloopStab σ).framing s).toFun ⟨v, hv⟩ t).toSubmodule ↔
      dropNewVec 0 m k w ∈ ((σ.framing s).toFun ⟨dropNewVec 0 m k v, hv'⟩ t).toSubmodule := by
  have h1 : (((deloopStab σ).framing s).toFun ⟨v, hv⟩ t).toSubmodule =
      ((σ.framing s).toFun ⟨_, ((fibre_insert σ.M s).subset hv).1⟩ t).toSubmodule.map
        (inclNew 0 m k).toLinearMap ⊔ ℝ ∙ newVec 0 m k :=
    Framing.hyperplane_toFun (inclNew 0 m k) norm_newVec adjoint_inclNew_newVec rfl
      (fibre_insert σ.M s) (basePlane_insert 0 m k) (σ.framing s) ⟨v, hv⟩ t
  rw [h1, σ.framing_congr_point s (adjoint_inclNew v) _ hv' t]
  constructor
  · intro hw
    obtain ⟨_, ⟨p, hp, rfl⟩, _, hq, rfl⟩ := Submodule.mem_sup.1 hw
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hq
    have h2 : dropNewVec 0 m k ((inclNew 0 m k).toLinearMap p + a • newVec 0 m k) = p := by
      rw [← adjoint_inclNew, map_add, map_smul, adjoint_inclNew_newVec, smul_zero, add_zero]
      exact StarProjection.adjoint_linearIsometry_apply _ p
    rw [h2]
    exact hp
  · intro hw
    rw [self_eq_inclNew_add w]
    exact Submodule.add_mem_sup ⟨_, hw, rfl⟩
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

/-- A configuration of points of the cube `(-1, 1)^m`, as a delooped tangle, goes to the same
configuration in the hyperplane of vanishing last coordinate. -/
theorem deloopStab_configuration (F : Set (Fin m → ℝ)) (hF : F.Finite)
    (h1 : ∀ p ∈ F, ∀ a, |p a| < 1) :
    ∃ σ : TangSimplex 0 m 0 (fun i => ((fun _ => ⦋1⦌ : Fin (m + 0) → SimplexCategory) i).len) l,
      ∀ s v, v ∈ fibre (deloopStab σ).M s ↔
        v (Sum.inr (newCoord m 0)) = 0 ∧
          (fun a => v (Sum.inr (skipNew m 0 (Fin.castAdd 0 a)))) ∈ F := by
  let A : Set ((Fin 0 → ℝ) × (Fin m → ℝ)) := (fun p => (Fin.elim0, p)) '' F
  refine ⟨TangSimplex.sheets A (hF.image _) (by rintro _ ⟨p, hp, rfl⟩; exact h1 p hp) 0 _ l,
    fun s v => ?_⟩
  change v ∈ fibre (insertSet _) s ↔ _
  rw [show fibre (insertSet _) s = _ from fibre_insert _ s, Set.mem_inter_iff,
    Set.mem_preimage, adjoint_inclNew, TangSimplex.mem_fibre_sheets_iff]
  simp only [Set.mem_ofPred_eq, inner_newVec]
  constructor
  · rintro ⟨⟨⟨p, hp, hpv⟩, -⟩, h0⟩
    have e : p = fun a => v (Sum.inr (skipNew m 0 (Fin.castAdd 0 a))) := by
      have := congrArg Prod.snd hpv
      simpa [dropNewVec] using this
    exact ⟨h0, e ▸ hp⟩
  · rintro ⟨h0, hp⟩
    refine ⟨⟨⟨_, hp, Prod.ext (Subsingleton.elim _ _) (by simp [dropNewVec])⟩, fun i => ?_⟩, h0⟩
    induction i using Fin.addCases with
    | left a =>
      have := abs_lt.1 (h1 _ hp a)
      simp only [dropNewVec, Sum.elim_inr]
      norm_num at this ⊢
      constructor <;> linarith [this.1, this.2]
    | right j => exact j.elim0

/-- In coordinates: as a delooped tangle of dimension zero the point `1/2` of the line goes to the
point `(1/2, 0)` of the plane, the new coordinate being the second. -/
theorem exists_deloopStab_half :
    ∃ σ : TangSimplex 0 1 0 (fun i => ((fun _ => ⦋1⦌ : Fin (1 + 0) → SimplexCategory) i).len) l,
      ∀ s v, v ∈ fibre (deloopStab σ).M s ↔
        v (Sum.inr (0 : Fin 2)) = 1 / 2 ∧ v (Sum.inr (1 : Fin 2)) = 0 := by
  obtain ⟨σ, hσ⟩ := deloopStab_configuration (m := 1) (l := l) {fun _ => (1 / 2 : ℝ)}
    (Set.finite_singleton _) (by rintro _ rfl _; norm_num)
  refine ⟨σ, fun s v => (hσ s v).trans ?_⟩
  have e0 : skipNew 1 0 (Fin.castAdd 0 (0 : Fin 1)) = (0 : Fin 2) := by decide
  have e1 : newCoord 1 0 = (1 : Fin 2) := by decide
  rw [e1, Set.mem_singleton_iff, funext_iff, Fin.forall_fin_one, e0]
  exact And.comm

/-- The vector of the new coordinate lies in every plane of every stabilised delooped tangle:
a plane `P` becomes `P ⊕ ℝu`. -/
theorem newVec_mem_plane (σ : TangSimplex 0 m k (fun i => (K i).len) l) (s : ExtSimplex l)
    (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (m + 1 + k))) (hv : v ∈ fibre (deloopStab σ).M s)
    (t : unitInterval) :
    newVec 0 m k ∈ (((deloopStab σ).framing s).toFun ⟨v, hv⟩ t).toSubmodule := by
  have h := ((fibre_insert σ.M s).subset hv).1
  rw [Set.mem_preimage, adjoint_inclNew] at h
  have h0 : dropNewVec 0 m k (newVec 0 m k) = 0 := by
    rw [← adjoint_inclNew, adjoint_inclNew_newVec]
  rw [deloopStab_mem_plane_iff σ s v hv h t, h0]
  exact Submodule.zero_mem _

/-- The image of the framed point lies at height `0` of the new coordinate, and at every time its
plane is `P ⊕ ℝu`, where `P` is the plane of the framed point and `u` the new unit vector. -/
theorem deloopStab_point_plane (s : ExtSimplex l)
    (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (m + 1 + k)))
    (hv : v ∈ fibre (deloopStab (TangSimplex.point 0 m k (fun i => (K i).len) l)).M s)
    (t : unitInterval) :
    v (Sum.inr (newCoord m k)) = 0 ∧
      (((deloopStab (TangSimplex.point 0 m k (fun i => (K i).len) l)).framing s).toFun
        ⟨v, hv⟩ t).toSubmodule =
          (basePlane 0 m k).map (inclNew 0 m k).toLinearMap ⊔ ℝ ∙ newVec 0 m k := by
  refine ⟨hv.2, (Framing.hyperplane_toFun (inclNew 0 m k) norm_newVec adjoint_inclNew_newVec rfl
    (fibre_insert _ s) (basePlane_insert 0 m k) _ ⟨v, hv⟩ t).trans ?_⟩
  exact congrArg (fun P : Submodule ℝ _ => P.map (inclNew 0 m k).toLinearMap ⊔ ℝ ∙ newVec 0 m k)
    (Submodule.range_starProjection _)

/-- The line `ℝ` as a framed `1`-tangle in itself has the zero plane at every time; its image,
the axis `0 × ℝ` of the plane, has at every point and time the line of the new coordinate as its
framing plane, `0 ⊕ ℝu = ℝu`. -/
theorem deloopStab_line_plane (K : Fin (0 + 1) → SimplexCategory) (s : ExtSimplex l)
    (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (0 + 1 + 1)))
    (hv : v ∈ fibre (deloopStab (TangSimplex.point 0 0 1 (fun i => (K i).len) l)).M s)
    (t : unitInterval) :
    v (Sum.inr 0) = 0 ∧
      (((deloopStab (TangSimplex.point 0 0 1 (fun i => (K i).len) l)).framing s).toFun
        ⟨v, hv⟩ t).toSubmodule = ℝ ∙ EuclideanSpace.single (Sum.inr (0 : Fin 2)) (1 : ℝ) := by
  refine ⟨hv.2, Submodule.eq_of_le_of_finrank_eq ?_ ?_ |>.symm⟩
  · exact (Submodule.span_singleton_le_iff_mem _ _).2 (newVec_mem_plane _ s v hv t)
  · rw [finrank_span_singleton (fun e => by
      simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 0 ⊕ Fin 2) => ‖w‖) e)]
    exact (((deloopStab (TangSimplex.point 0 0 1 (fun i => (K i).len) l)).framing s).toFun
        ⟨v, hv⟩ t).2.2.symm

/-- The point at height `1 / 2` of the new coordinate is a delooped tangle in no image: the
images lie at height `0`, and the map is not onto. -/
theorem exists_ne_deloopStab :
    ∃ τ : TangSimplex 0 (m + 1) 0
      (fun i => (((insertIndex m 0).obj fun _ => ⦋1⦌) i).len) l,
      ∀ σ : TangSimplex 0 m 0
        (fun i => ((fun _ => ⦋1⦌ : Fin (m + 0) → SimplexCategory) i).len) l,
        deloopStab σ ≠ τ := by
  let p : Fin (m + 1) → ℝ := Pi.single (Fin.last m) (1 / 2)
  let A : Set ((Fin 0 → ℝ) × (Fin (m + 1) → ℝ)) := {(Fin.elim0, p)}
  have hp : ∀ b, |p b| < 1 := fun b => by
    simp only [p, Pi.single_apply]
    split_ifs <;> norm_num
  refine ⟨TangSimplex.sheets A (Set.finite_singleton _) (by rintro _ rfl; exact hp) 0 _ l,
    fun σ h => ?_⟩
  let v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (m + 1 + 0)) :=
    WithLp.toLp 2 (Sum.elim Fin.elim0 fun i => p (Fin.cast (Nat.add_zero _) i))
  have hmem : v ∈ fibre (TangSimplex.sheets A (Set.finite_singleton _)
      (by rintro _ rfl; exact hp) 0
      (fun i => (((insertIndex m 0).obj fun _ => ⦋1⦌) i).len) l).M (ExtSimplex.vertex 0) := by
    refine (TangSimplex.mem_fibre_sheets_iff _ _ _ _ _).2 ⟨?_, fun i => ?_⟩
    · exact Prod.ext (Subsingleton.elim _ _) (funext fun a => by simp [v])
    · have hlen : (((insertIndex m 0).obj fun _ => ⦋1⦌) i).len = 1 := by
        rcases eq_newCoord_or_skipNew i with rfl | ⟨j, rfl⟩ <;>
          simp [insertIndex_eq, selectIndex]
      have hi := abs_lt.1 (hp i)
      simp only [v, Sum.elim_inr, hlen]
      norm_num
      exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
  rw [← h] at hmem
  have h0 : (0 : ℝ) = 1 / 2 := by
    have h1 : v (Sum.inr (newCoord m 0)) = 0 := hmem.2
    simpa [v, p, newCoord] using h1.symm
  norm_num at h0

/-- Two tangles with the same stabilised manifold have the same manifold. -/
theorem deloopStab_M_injective (σ τ : TangSimplex 0 m k (fun i => (K i).len) l)
    (h : (deloopStab σ).M = (deloopStab τ).M) : σ.M = τ.M := by
  ext x
  let y : Total 0 (m + 1 + k) l := (x.1, fun i => (insertSlot m k i).elim 0 x.2.1, x.2.2)
  have hd : dropNew y = x := Prod.ext rfl (Prod.ext (funext fun j => by simp [y, dropNew]) rfl)
  have := Set.ext_iff.1 h y
  change (dropNew y ∈ σ.M ∧ _) ↔ (dropNew y ∈ τ.M ∧ _) at this
  rw [hd] at this
  simpa [y] using this

/-! ### The functor between the `(∞, k)`-categories -/

section Disk

variable {b : Fin (0 + k) → SimplexCategory}

/-- The stabilised simplex at the level `b`. -/
noncomputable abbrev stab (σ : TangSimplex m 0 k (fun i => (b i).len) l) :
    TangSimplex (m + 1) 0 k (fun i => (b i).len) l :=
  ((Tang.stabilisation m k).app (op b)).app (op ⦋l⦌) σ

/-- The intervals are kept and the manifold is placed in the hyperplane. -/
theorem stab_I_and_mem_iff (σ : TangSimplex m 0 k (fun i => (b i).len) l)
    (x : Total (m + 1) (0 + k) l) :
    (stab σ).I = σ.I ∧ (x ∈ (stab σ).M ↔
      ((fun i => x.1 i.castSucc, x.2) : Total m (0 + k) l) ∈ σ.M ∧ x.1 (Fin.last m) = 0) :=
  ⟨rfl, Iff.rfl⟩

/-- A vector lies in a plane of the stabilised framing exactly when, without its last coordinate,
it lies in the old plane. -/
theorem stab_mem_plane_iff (σ : TangSimplex m 0 k (fun i => (b i).len) l) (s : ExtSimplex l)
    (v : EuclideanSpace ℝ (Fin (m + 1) ⊕ Fin (0 + k))) (hv : v ∈ fibre (stab σ).M s)
    (hv' : dropLast m (0 + k) v ∈ fibre σ.M s) (t : unitInterval)
    (w : EuclideanSpace ℝ (Fin (m + 1) ⊕ Fin (0 + k))) :
    w ∈ (((stab σ).framing s).toFun ⟨v, hv⟩ t).toSubmodule ↔
      dropLast m (0 + k) w ∈ ((σ.framing s).toFun ⟨dropLast m (0 + k) v, hv'⟩ t).toSubmodule :=
  TangSimplex.mem_stabilize_framing_iff σ s v hv hv' t w

/-- The vector of the new coordinate lies in every plane. -/
theorem lastVec_mem_plane (σ : TangSimplex m 0 k (fun i => (b i).len) l) (s : ExtSimplex l)
    (v : EuclideanSpace ℝ (Fin (m + 1) ⊕ Fin (0 + k))) (hv : v ∈ fibre (stab σ).M s)
    (t : unitInterval) :
    lastVec m (0 + k) ∈ (((stab σ).framing s).toFun ⟨v, hv⟩ t).toSubmodule := by
  have hv' : dropLast m (0 + k) v ∈ fibre σ.M s := hv.1
  rw [stab_mem_plane_iff σ s v hv hv' t]
  convert Submodule.zero_mem _
  ext i
  rcases i with i | j <;> simp [dropLast, lastVec, Fin.castSucc_ne_last]

/-- The framed point of `ℝ^m` goes to that of `ℝ^(m+1)`, with its intervals and framing. -/
theorem stab_point :
    stab (TangSimplex.point m 0 k (fun i => (b i).len) l) =
      TangSimplex.point (m + 1) 0 k (fun i => (b i).len) l := by
  refine TangSimplex.ext_framing (PBordSimplex.ext rfl ?_) fun s v hv hv' t => ?_
  · ext x
    refine ⟨fun ⟨⟨h1, h2, h3⟩, h0⟩ => ⟨funext fun i => ?_, h2, h3⟩,
      fun ⟨h1, h2, h3⟩ => ⟨⟨funext fun i => congrFun h1 i.castSucc, h2, h3⟩,
        congrFun h1 (Fin.last m)⟩⟩
    induction i using Fin.lastCases with
    | last => exact h0
    | cast i => exact congrFun h1 i
  · have h1 := ((stab (TangSimplex.point m 0 k (fun i => (b i).len) l)).framing s).map_one ⟨v, hv⟩
    refine Subtype.ext (ContinuousLinearMap.IsStarProjection.ext_iff ?_ ?_ |>.2 ?_)
    · exact (((stab (TangSimplex.point m 0 k (fun i => (b i).len) l)).framing s).toFun
        ⟨v, hv⟩ t).2.1
    · exact (((TangSimplex.point (m + 1) 0 k (fun i => (b i).len) l).framing s).toFun
        ⟨v, hv'⟩ t).2.1
    · exact Eq.trans h1 (Submodule.range_starProjection _).symm

/-- An empty tangle goes to the empty tangle over the same intervals. -/
theorem stab_empty (I : ∀ i, IntSimplex (b i).len l) :
    stab (TangSimplex.empty m (k := fun i => (b i).len) I) =
      TangSimplex.empty (m + 1) (k := fun i => (b i).len) I := by
  refine TangSimplex.ext_framing (PBordSimplex.ext rfl ?_) fun s v hv hv' t => hv'.elim
  ext x
  exact ⟨fun h => h.1.elim, fun h => h.elim⟩

/-- The functors are injective on simplices. -/
theorem stab_injective :
    Function.Injective fun σ : TangSimplex m 0 k (fun i => (b i).len) l => stab σ :=
  TangSimplex.stabilize_injective

/-- The point of `ℝ^(m+1)` moved to height one is in no image: the functor is not onto. -/
theorem translate_point_ne_stab (σ : TangSimplex m 0 k (fun i => (b i).len) l) :
    stab σ ≠ (TangSimplex.point (m + 1) 0 k (fun i => (b i).len) l).translate
      (Pi.single (Fin.last m) 1) := by
  intro h
  let y : Total (m + 1) (0 + k) l :=
    (Pi.single (Fin.last m) 1, fun _ => -2, ExtSimplex.vertex 0)
  have hy : y ∈ ((TangSimplex.point (m + 1) 0 k (fun i => (b i).len) l).translate
      (Pi.single (Fin.last m) 1)).M := by
    refine ⟨sub_self _, fun a => a.elim0, fun i => ?_⟩
    have hlen : (0 : ℝ) ≤ ((b i).len : ℝ) := Nat.cast_nonneg _
    simp only [y, standardIntervals, Fin.val_last, Fin.val_zero]
    constructor <;> push_cast <;> linarith
  rw [← h] at hy
  exact absurd hy.2 (by simp [y])

/-- A finite configuration of points of `ℝ^m` is a tangle, and it goes to the same configuration
in the hyperplane of `ℝ^(m+1)`. -/
theorem stab_configuration (c : Fin (0 + 0) → SimplexCategory)
    (F : Set (EuclideanSpace ℝ (Fin m ⊕ Fin (0 + 0)))) (hF : F.Finite) :
    ∃ σ : TangSimplex m 0 0 (fun i => (c i).len) l, ∀ s,
      fibre σ.M s = F ∧ fibre (stab σ).M s = inclLast m (0 + 0) '' F := by
  obtain ⟨σ, hσ⟩ := (TangSimplex.exists_fibre_eq_iff_finite F (fun i => (c i).len) l).2 hF
  refine ⟨σ, fun s => ⟨hσ s, ?_⟩⟩
  ext v
  constructor
  · intro hv
    refine ⟨dropLast m (0 + 0) v, hσ s ▸ (hv.1 : dropLast m (0 + 0) v ∈ fibre σ.M s), ?_⟩
    have h0 : v (Sum.inl (Fin.last m)) = 0 := hv.2
    have h := self_eq_inclLast_add v
    rw [h0, zero_smul] at h
    exact (h.trans (add_zero _)).symm
  · rintro ⟨u, hu, rfl⟩
    refine ⟨?_, by simp [inclLast]⟩
    have hd : dropLast m (0 + 0) (inclLast m (0 + 0) u) = u := by
      ext i
      rcases i with i | j <;> simp [dropLast, inclLast]
    have : dropLast m (0 + 0) (inclLast m (0 + 0) u) ∈ fibre σ.M s := by rw [hd, hσ s]; exact hu
    exact this

/-- Two steps put a tangle into the first coordinates: the last two vanish. -/
theorem stab_stab_mem_iff (σ : TangSimplex m 0 k (fun i => (b i).len) l)
    (x : Total (m + 2) (0 + k) l) :
    x ∈ (stab (stab σ)).M ↔
      ((fun i => x.1 i.castSucc.castSucc, x.2) : Total m (0 + k) l) ∈ σ.M ∧
        x.1 (Fin.last m).castSucc = 0 ∧ x.1 (Fin.last (m + 1)) = 0 :=
  ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩

/-! ### The functor and the map of deloopings -/

/-- The point of `ℝ^(m+k)` of a point of `ℝ^m × ℝ^k`. -/
def join (x : Total m (0 + k) l) : Total 0 (m + k) l :=
  (Fin.elim0, Fin.append x.1 (fun j => x.2.1 (Fin.natAdd 0 j)), x.2.2)

/-- The vector of `ℝ^(m+k)` of a vector of `ℝ^m × ℝ^k`. -/
def joinVec (w : EuclideanSpace ℝ (Fin m ⊕ Fin (0 + k))) :
    EuclideanSpace ℝ (Fin 0 ⊕ Fin (m + k)) :=
  WithLp.toLp 2 (Sum.elim Fin.elim0
    (Fin.append (fun i => w (Sum.inl i)) fun j => w (Sum.inr (Fin.natAdd 0 j))))

/-- A tangle in `ℝ^m × ℝ^k` and a delooped one have the same points and the same planes. -/
def SameTangle {p : Fin (0 + k) → ℕ} {q : Fin (m + k) → ℕ} (τ : TangSimplex m 0 k p l)
    (σ : TangSimplex 0 m k q l) : Prop :=
  (∀ x, x ∈ τ.M ↔ join x ∈ σ.M) ∧
    ∀ s v (hv : v ∈ fibre τ.M s) (hv' : joinVec v ∈ fibre σ.M s) t w,
      w ∈ ((τ.framing s).toFun ⟨v, hv⟩ t).toSubmodule ↔
        joinVec w ∈ ((σ.framing s).toFun ⟨joinVec v, hv'⟩ t).toSubmodule

/-- The framed points of the two forms are the same tangle. -/
theorem sameTangle_point (c : Fin k → SimplexCategory) :
    SameTangle (TangSimplex.point m 0 k (fun i => (Fin.append Fin.elim0 c i).len) l)
      (TangSimplex.point 0 m k (fun i => (Fin.append (fun _ : Fin m => ⦋1⦌) c i).len) l) := by
  refine ⟨fun x => ⟨fun ⟨h1, _, h3⟩ => ⟨Subsingleton.elim _ _, fun a => ?_, fun i => ?_⟩,
    fun ⟨_, h2, h3⟩ => ⟨funext fun a => ?_, fun a => a.elim0, fun i => ?_⟩⟩,
    fun s v hv hv' t w => ?_⟩
  · simp [join, h1]
  · induction i using Fin.addCases with
    | left a =>
      simp [join, h1, standardIntervals]
    | right j =>
      have h := h3 (Fin.natAdd 0 j)
      simpa [join, standardIntervals] using h
  · simpa [join] using h2 a
  · induction i using Fin.addCases with
    | left a => exact a.elim0
    | right j =>
      have h := h3 (Fin.natAdd m j)
      simpa [join, standardIntervals] using h
  · have e1 : w ∈ basePlane m 0 k ↔ joinVec w ∈ basePlane 0 m k :=
      ⟨fun h j => by simpa [joinVec] using h j, fun h j => by simpa [joinVec] using h j⟩
    change w ∈ (basePlane m 0 k).starProjection.range ↔
      joinVec w ∈ (basePlane 0 m k).starProjection.range
    rwa [Submodule.range_starProjection, Submodule.range_starProjection]

/-- Without the new coordinate, the joined point is the point without the last coordinate. -/
theorem dropNew_join (x : Total (m + 1) (0 + k) l) :
    dropNew (join x) = join ((fun i => x.1 i.castSucc, x.2) : Total m (0 + k) l) := by
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
  induction i using Fin.addCases <;> simp [join, dropNew, skipNew]

/-- The same for vectors. -/
theorem dropNewVec_joinVec (w : EuclideanSpace ℝ (Fin (m + 1) ⊕ Fin (0 + k))) :
    dropNewVec 0 m k (joinVec w) = joinVec (dropLast m (0 + k) w) := by
  ext i
  rcases i with i | i
  · exact i.elim0
  · induction i using Fin.addCases <;> simp [joinVec, dropNewVec, dropLast, skipNew]

/-- Tangles that are the same go to tangles that are the same: the functor and the map of
deloopings are induced by the same inclusion. -/
theorem sameTangle_stab (τ : TangSimplex m 0 k (fun i => (b i).len) l)
    (σ : TangSimplex 0 m k (fun i => (K i).len) l) (h : SameTangle τ σ) :
    SameTangle (stab τ) (deloopStab σ) := by
  refine ⟨fun x => ?_, fun s v hv hv' t w => ?_⟩
  · have hn : (join x).2.1 (newCoord m k) = x.1 (Fin.last m) := by simp [join, newCoord]
    change _ ∧ _ ↔ dropNew (join x) ∈ σ.M ∧ (join x).2.1 (newCoord m k) = 0
    rw [dropNew_join, hn, ← h.1]
    rfl
  · have h1 : dropLast m (0 + k) v ∈ fibre τ.M s := hv.1
    have h2 : dropNewVec 0 m k (joinVec v) ∈ fibre σ.M s := by
      have := ((fibre_insert σ.M s).subset hv').1
      rwa [Set.mem_preimage, adjoint_inclNew] at this
    have h3 : joinVec (dropLast m (0 + k) v) ∈ fibre σ.M s := dropNewVec_joinVec v ▸ h2
    rw [stab_mem_plane_iff τ s v hv h1 t, deloopStab_mem_plane_iff σ s _ hv' h2 t,
      h.2 s _ h1 h3 t, σ.framing_congr_point s (dropNewVec_joinVec v) h2 h3 t, dropNewVec_joinVec]

end Disk

end StabilisationSanity

end HigherTangle
