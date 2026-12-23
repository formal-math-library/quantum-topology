import Canon.TangleGeneral.Values.Proofs.Exchange.Members.GraphMember
import Canon.TangleGeneral.Values.Proofs.Exchange.Members.Theory

/-!
# Planar members with bent framings

The hypersurfaces of a planar height with a weight of the differential have the points of the
planar member.  With weights interpolated from the vertices they are natural in the intervals and
the parameters.  So at each parameter there is an edge from the planar member to the member of
sheets of the height, in every step which contains the member.

## Main definitions

* `TangleGeneral.Values.IsSolidModel.bentTangle`: the tangle of parameters and weights.
* `TangleGeneral.Values.IsSolidModel.bentEdge`: the edge at a parameter.

## Main results

* `TangleGeneral.Values.IsSolidModel.bentTangle_zero`: **at weight zero the planar member.**
* `TangleGeneral.Values.IsSolidModel.bentTangle_one`: **at weight one the member of sheets.**
* `TangleGeneral.Values.IsSolidModel.bentEdge_spatial_zero`, `bentEdge_spatial_one`: its ends.
* `TangleGeneral.Values.constMark_bentEdge_mem`: **the steps with the member contain it.**
-/

open CategoryTheory Opposite Set Function HigherBord HigherTangle
open TangleGeneral.Higher
open TangleGeneral.Continuous (constMark markedSub MarkCondition simplexMembers)
open TangleGeneral.Labels (baseMap)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Values

variable {j p l m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K K' : Fin 3 → SimplexCategory}
  {G : SolidGrid E K} {q : (Fin 2 → ℝ) × E → ℝ} (ε : Fin p → ℝ)

namespace IsSolidModel

variable (h : IsSolidModel G q) (hε : ∀ a, |ε a| = 1)

/-- **The tangle of a tuple of parameters and weights.** -/
def bentTangle (v : Fin (l + 1) → E) (u : Fin (l + 1) → ℝ) :
    TangSimplex 0 (j + 1) (p + 2) (fun i ↦ ((solidLevel j p).obj K i).len) l :=
  (Hypersurface.ofHeightBent (levelIntervals G j p v)
    (planarHeight ε fun x ↦ q (x.1, interpolate v x.2))
    (contDiff_planarHeight ε (h.isPlanar (j := j) ε hε v).smooth)
    (h.isPlanar ε hε v).exists_slope (fun s ↦ interpolate u s.1)
    ((interpolate u).continuous.comp continuous_subtype_val)).toTang

/-- Its points are those of the member. -/
theorem bentTangle_toPBordSimplex (v : Fin (l + 1) → E) (u : Fin (l + 1) → ℝ) :
    (h.bentTangle (j := j) ε hε v u).toPBordSimplex = (h.tangle ε hε v).toPBordSimplex :=
  rfl

/-- **At weight zero it is the member.** -/
theorem bentTangle_zero (v : Fin (l + 1) → E) {u : Fin (l + 1) → ℝ} (hu : ∀ i, u i = 0) :
    h.bentTangle (j := j) ε hε v u = h.tangle ε hε v :=
  Hypersurface.toTang_ofHeightBent_zero _ _ _ _ _ _ fun s ↦ by simp [interpolate_apply, hu]

/-- **At weight one it is the member of sheets of the height.** -/
theorem bentTangle_one (v : Fin (l + 1) → E) {u : Fin (l + 1) → ℝ} (hu : ∀ i, u i = 1) :
    h.bentTangle (j := j) ε hε v u =
      (graphMember j (planarHeight ε fun x ↦ q (x.1, interpolate v x.2))
        (contDiff_planarHeight ε (h.isPlanar (j := j) ε hε v).smooth)).sheet.tangle
        (isPlaced_graphMember _ _ (h.isPlanar ε hε v).exists_slope) :=
  Hypersurface.toTang_ofHeightBent_one _ _ _ _ _ fun s ↦ by
    simp [interpolate_apply, hu, s.2]

/-- Models agreeing at the corresponding parameters, with the same weights, give equal tangles. -/
theorem spatial_bentTangle_congr {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {G' : SolidGrid E' K} {q' : (Fin 2 → ℝ) × E' → ℝ} (h' : IsSolidModel G' q')
    (v : Fin (l + 1) → E) (v' : Fin (m + 1) → E') (u : Fin (l + 1) → ℝ)
    (f : Fin (m + 1) → Fin (l + 1))
    (hlo : ∀ r y (s : ExtSimplex m),
      G.lo r y (interpolate (v ∘ f) s.1) = G'.lo r y (interpolate v' s.1))
    (hhi : ∀ r y (s : ExtSimplex m),
      G.hi r y (interpolate (v ∘ f) s.1) = G'.hi r y (interpolate v' s.1))
    (hq : ∀ z (s : ExtSimplex m),
      q (z, interpolate (v ∘ f) s.1) = q' (z, interpolate v' s.1)) :
    (h.bentTangle (j := j) ε hε v u).spatial f = h'.bentTangle ε hε v' (u ∘ f) := by
  refine TangSimplex.ext_framing ((congrArg (PBordSimplex.spatial f)
    (bentTangle_toPBordSimplex (j := j) ε h hε v u)).trans ((congrArg TangSimplex.toPBordSimplex
      (spatial_tangle_congr (j := j) ε h h' hε v v' f hlo hhi hq)).trans
    (bentTangle_toPBordSimplex ε h' hε v' (u ∘ f)).symm)) fun s w hw hw' t ↦ ?_
  have hd : ∀ (z : Fin 2 → ℝ) w', fderiv ℝ q (z, interpolate v (ExtSimplex.map f s).1) (w', 0) =
      fderiv ℝ q' (z, interpolate v' s.1) (w', 0) := fun z w' ↦ by
    have e₁ : HasFDerivAt (fun z ↦ q (z, interpolate (v ∘ f) s.1)) _ z :=
      (h.smooth.differentiable (by simp) (z, _)).hasFDerivAt.comp z (hasFDerivAt_prodMk_left z _)
    have e₂ : HasFDerivAt (fun z ↦ q' (z, interpolate v' s.1)) _ z :=
      (h'.smooth.differentiable (by simp) (z, _)).hasFDerivAt.comp z (hasFDerivAt_prodMk_left z _)
    have e := congrArg (fun g ↦ fderiv ℝ g z w') (funext fun z ↦ hq z s)
    simp only [e₁.fderiv, e₂.fderiv] at e
    rw [show interpolate v (ExtSimplex.map f s).1 = interpolate (v ∘ f) s.1 from
      interpolate_pushforward v f s.1]
    simpa using e
  refine congrArg (addLinePlane Hypersurface.finrank_normal) (Subtype.ext ?_)
  refine congrArg₂ (fun (g : Fin (j + 1 + (p + 2)) → ℝ) (c : ℝ) ↦ planeVector
    ((1 - (t : ℝ)) • g + (t : ℝ) • Pi.single (Fin.castAdd (p + 2) (Fin.last j)) 1 +
      (c * ((t : ℝ) * (1 - t))) • (Pi.single (topAxis j (p + 2)) 1 - g))) ?_ ?_
  · exact planeGradient_pull ε h.smooth h'.smooth _ _ _ hd
  · exact interpolate_pushforward u f s.1

/-- Selecting intervals. -/
theorem bentTangle_reindex (θ : K' ⟶ K) (v : Fin (l + 1) → E) (u : Fin (l + 1) → ℝ) :
    (h.bentTangle (j := j) ε hε v u).reindex
        (fun i ↦ ((solidLevel j p).map θ i).toOrderHom) =
      (h.reindex θ).bentTangle ε hε v u := by
  have key : ∀ {I I' : ∀ i, IntSimplex ((solidLevel j p).obj K' i).len l} (_ : I = I')
      {q₀ : (Fin 2 → ℝ) × (Fin (l + 1) → ℝ) → ℝ} (a : IsPlanar I ε q₀) (b : IsPlanar I' ε q₀)
      (w : ExtSimplex l → ℝ) (hw : Continuous w),
      (Hypersurface.ofHeightBent I (planarHeight ε q₀) (contDiff_planarHeight ε a.smooth)
        a.exists_slope w hw).toTang =
      (Hypersurface.ofHeightBent I' (planarHeight ε q₀) (contDiff_planarHeight ε b.smooth)
        b.exists_slope w hw).toTang := by
    intro I I' e q₀ a b w hw
    subst e
    rfl
  refine (Hypersurface.reindex_toTang _ _).trans ((congrArg Hypersurface.toTang
    (Hypersurface.reindex_ofHeightBent _ _ _ _ _ _ _)).trans ?_)
  exact key (levelIntervals_reindex θ v) ((h.isPlanar ε hε v).reindex _)
    ((h.reindex θ).isPlanar ε hε v) _ _

variable (pt : E)

/-- **The edge at a parameter** from the member to the member of sheets. -/
def bentEdge : TangSimplex 0 (j + 1) (p + 2) (fun i ↦ ((solidLevel j p).obj K i).len) 1 :=
  h.bentTangle ε hε (fun _ ↦ pt) ![0, 1]

/-- Selecting intervals of the edge. -/
theorem bentEdge_reindex (θ : K' ⟶ K) :
    (h.bentEdge (j := j) ε hε pt).reindex (fun i ↦ ((solidLevel j p).map θ i).toOrderHom) =
      (h.reindex θ).bentEdge ε hε pt :=
  bentTangle_reindex ε h hε θ _ _

/-- The points of the edge are those of the member. -/
theorem bentEdge_toPBordSimplex :
    (h.bentEdge (j := j) ε hε pt).toPBordSimplex =
      (h.tangle ε hε fun _ : Fin 2 ↦ pt).toPBordSimplex :=
  rfl

/-- **It starts at the member.** -/
theorem bentEdge_spatial_zero :
    (h.bentEdge (j := j) ε hε pt).spatial (fun _ : Fin 1 ↦ 0) =
      h.tangle ε hε fun _ : Fin 1 ↦ pt :=
  (spatial_bentTangle_congr ε h hε h (fun _ ↦ pt) (fun _ ↦ pt) ![0, 1] _ (fun _ _ _ ↦ rfl)
    (fun _ _ _ ↦ rfl) fun _ _ ↦ rfl).trans (h.bentTangle_zero ε hε _ fun _ ↦ rfl)

/-- **It ends at the member of sheets**, at the parameter. -/
theorem bentEdge_spatial_one :
    let h' := h.comap (ContinuousAffineMap.const ℝ E pt)
    (h.bentEdge (j := j) ε hε pt).spatial (fun _ : Fin 1 ↦ 1) =
      (graphMember (l := 0) j (planarHeight ε fun x ↦ q (x.1, pt))
        (contDiff_planarHeight ε
          (h'.isPlanar (j := j) ε hε fun _ : Fin 1 ↦ pt).smooth)).sheet.tangle
        (isPlaced_graphMember _ _ (h'.isPlanar ε hε fun _ : Fin 1 ↦ pt).exists_slope) := by
  intro h'
  have e : ∀ s : ExtSimplex 0, interpolate (fun _ : Fin 1 ↦ pt) s.1 = pt := fun s ↦ by
    rw [interpolate_apply, ← Finset.sum_smul, s.2, one_smul]
  exact (spatial_bentTangle_congr ε h hε h' (fun _ ↦ pt) (fun _ ↦ pt) ![0, 1] _
    (fun r y s ↦ congrArg (G.lo r y) (e s)) (fun r y s ↦ congrArg (G.hi r y) (e s))
    fun z s ↦ congrArg (fun x ↦ q (z, x)) (e s)).trans (h'.bentTangle_one ε hε _ fun _ ↦ rfl)

end IsSolidModel

/-! ### With a mark -/

/-- A class of tangles with a constant mark sees only the points. -/
theorem mem_markedSub_constMark_congr {k n : ℕ} {V : Type} [TopologicalSpace V]
    {C : MarkCondition k n V} (v : V) {d : (Fin (k + n) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} {σ σ' : ((Tang 0 k n).obj d).obj L}
    (e : TangSimplex.toPBordSimplex σ = TangSimplex.toPBordSimplex σ')
    (hσ : (markedSub C (baseMap 0 k n)).Mem (((constMark k n v).app d).app L σ)) :
    (markedSub C (baseMap 0 k n)).Mem (((constMark k n v).app d).app L σ') := by
  intro s x z hz
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = ((constMark k n v).app d).app L σ := ⟨_, rfl⟩
  obtain ⟨μ', hμ'⟩ : ∃ μ', μ' = ((constMark k n v).app d).app L σ' := ⟨_, rfl⟩
  rw [← hμ] at hσ
  rw [← hμ'] at hz ⊢
  have hU : (simplexMembers μ s).base.union = (simplexMembers μ' s).base.union := by
    subst hμ hμ'
    exact congrArg (fun b ↦ ((Continuous.stableTuple b).toFamily.member s).union) e
  by_cases hx : x ∈ (simplexMembers μ' s).base.union
  swap
  · rw [Continuous.label_simplexMembers_of_notMem _ hx] at hz
    exact absurd hz (by simp)
  rw [Continuous.label_simplexMembers_of_mem _ hx, Option.some.injEq] at hz
  have h : C.Good (simplexMembers μ s).base.union x v := by
    have h := hσ s x _ (Continuous.label_simplexMembers_of_mem μ (hU ▸ hx))
    subst hμ
    exact h
  rw [hU] at h
  subst hμ'
  rw [← hz]
  exact h

/-- **The marked edge lies in a step** when the member does. -/
theorem constMark_bentEdge_mem (w : Mark (j + 1) (p + 1)) (h : IsSolidModel G q)
    (hε : ∀ a, |ε a| = 1) (pt : E) {i : ℕ}
    (hm : (memberStep j p i).Mem
      ((markedMember ε w h hε).app (op (SimplexCategory.mk 1)) fun _ ↦ pt)) :
    (memberStep j p i).Mem
      (((constMark (j + 1) (p + 2) w).app (op ((solidLevel j p).obj K))).app
        (op (SimplexCategory.mk 1)) (h.bentEdge ε hε pt)) :=
  mem_markedSub_constMark_congr w (σ := (h.member ε hε).app (op (SimplexCategory.mk 1)) fun _ ↦ pt)
    (σ' := h.bentEdge (j := j) ε hε pt) (h.bentEdge_toPBordSimplex ε hε pt).symm hm

end TangleGeneral.Values
