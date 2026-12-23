/-
Charts in which a polyhedron is one of the models of a simple polyhedron in a hyperplane.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.Polyhedra
import Canon.Lemmas.SimplicialComplex.PLComposition
import Canon.Lemmas.Topology.PiecewiseLinear.CubeEmbedding
import Canon.Lemmas.HandleCalculus.Shadow.Defs
import Canon.Topology.PiecewiseLinear.SimplePolyhedron

/-!
# Model charts

A polyhedron has a model chart at a point when a PL cube of the ambient set carries a model,
placed in the hyperplane of the first three coordinates, onto it.  Such a chart gives both the
kind of the point and local flatness there.

## Main definitions and results

* `HandleCalculus.Shadow.IsLocalModel.isPLPointOfKind`: a model chart gives the kind of the point.
* `HandleCalculus.Shadow.IsLocalModel.image`, `HandleCalculus.Shadow.IsLocalModel.enlarge`: transport.
* `HandleCalculus.Shadow.HasGerm`: near a point a subset of `ℝ⁴` is a cone of `ℝ³ × 0` up to a PL
  homeomorphism of space.
* `HandleCalculus.Shadow.HasGerm.isLocalModel`: germs give model charts.
-/

noncomputable section

open Set Topology Geometry Geometry.SimplicialComplex

namespace HandleCalculus.Shadow

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- A PL embedding after a PL embedding is a PL embedding. -/
theorem isPLEmbeddingOn_comp {n : Type*} [NormedAddCommGroup n] [NormedSpace ℝ n] {X : Set n}
    {Y : Set E} {f : n → E} {g : E → F} (hg : IsPLEmbeddingOn Y g) (hf : IsPLEmbeddingOn X f)
    (h : MapsTo f X Y) : IsPLEmbeddingOn X (g ∘ f) := by
  obtain ⟨hgi, S, rfl, hS, hgS⟩ := hg
  obtain ⟨hfi, T, rfl, hT, hfT⟩ := hf
  refine ⟨hgi.comp hfi h, T, rfl, hT, ?_⟩
  exact exists_subdivision_comp (K := T) (L := S) (fun x => ⟨f x, h x.2⟩) (fun y => g y) hfT hgS

/-- The points of `ℝ⁴` over a subset of `ℝ³` in the hyperplane of the first three coordinates. -/
def flat (m : Set (Fin 3 → ℝ)) : Set (Fin 4 → ℝ) :=
  {p | p 3 = 0 ∧ Fin.init p ∈ m}

/-- The first three of four coordinates. -/
@[simp] theorem init_eq (p : Fin 4 → ℝ) : (Fin.init p : Fin 3 → ℝ) = ![p 0, p 1, p 2] := by
  ext i
  fin_cases i <;> rfl

/-- The hyperplane of the first three coordinates, as an affine map. -/
def hyperplane : (Fin 3 → ℝ) →ᵃ[ℝ] (Fin 4 → ℝ) :=
  (LinearMap.pi ![LinearMap.proj 0, LinearMap.proj 1, LinearMap.proj 2, 0]).toAffineMap

theorem hyperplane_apply (q : Fin 3 → ℝ) : hyperplane q = ![q 0, q 1, q 2, 0] := by
  ext i
  fin_cases i <;> simp [hyperplane]

/-- The hyperplane is injective. -/
theorem injective_hyperplane : Function.Injective hyperplane := fun p q h => by
  simp only [hyperplane_apply] at h
  ext i
  fin_cases i
  · simpa using congrFun h 0
  · simpa using congrFun h 1
  · simpa using congrFun h 2

/-- A model chart gives the kind of the point. -/
theorem IsLocalModel.isPLPointOfKind {W X : Set E} {m : Set (Fin 3 → ℝ)} {x : E}
    (h : IsLocalModel X W m x) (hm : IsCompactPolyhedron m) (hmc : m ⊆ Icc (-1) 1)
    (hXW : X ⊆ W) : IsPLPointOfKind X m x := by
  obtain ⟨g, hg, hg0, hgW, hgn, hgX⟩ := h
  have hι : MapsTo hyperplane m (Icc (-1 : Fin 4 → ℝ) 1) := fun q hq => by
    have := hmc hq
    simp only [mem_Icc, Pi.le_def, Fin.forall_fin_succ] at this ⊢
    simp only [hyperplane_apply]
    simpa using this
  have hemb : IsPLEmbeddingOn m hyperplane := by
    obtain ⟨T, hT, hTs⟩ := hm
    exact ⟨injective_hyperplane.injOn, T, hTs, hT, T, hT, rfl, fun s _ =>
      ⟨hyperplane, fun _ _ => rfl⟩⟩
  have hflat : ∀ q ∈ m, hyperplane q ∈ flat m := fun q hq => by
    rw [hyperplane_apply]
    refine ⟨by simp, ?_⟩
    have : ![q 0, q 1, q 2] = q := by ext i; fin_cases i <;> rfl
    simpa [this] using hq
  have him : (g ∘ hyperplane) '' m = g '' Icc (-1) 1 ∩ X := by
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨mem_image_of_mem g (hι hq), (hgX _ (hι hq)).2 (hflat q hq)⟩
    · rintro ⟨⟨p, hp, rfl⟩, hy⟩
      obtain ⟨h3, hm'⟩ := (hgX p hp).1 hy
      refine ⟨_, hm', congrArg g ?_⟩
      rw [hyperplane_apply]
      ext i
      fin_cases i <;> simp [h3, Fin.init]
  refine ⟨g ∘ hyperplane, isPLEmbeddingOn_comp hg hemb hι, ?_, ?_, ?_⟩
  · simp [hyperplane, hg0]
  · exact him ▸ inter_subset_right
  · rw [him]
    exact Filter.inter_mem (nhdsWithin_mono x hXW hgn) self_mem_nhdsWithin

/-- A model chart in a part of `W'` which is a neighbourhood of the point is one in `W'`. -/
theorem IsLocalModel.enlarge {W W' X X' : Set E} {m : Set (Fin 3 → ℝ)} {x : E}
    (h : IsLocalModel X W m x) (hW : W ⊆ W') (hn : W ∈ 𝓝[W'] x)
    (hX : ∀ y ∈ W, y ∈ X' ↔ y ∈ X) : IsLocalModel X' W' m x := by
  obtain ⟨g, hg, hg0, hgW, hgn, hgX⟩ := h
  refine ⟨g, hg, hg0, hgW.trans hW, nhdsWithin_le_of_mem hn hgn, fun p hp => ?_⟩
  rw [hX _ (hgW (mem_image_of_mem g hp)), hgX p hp]

/-- A PL embedding carries model charts along. -/
theorem IsLocalModel.image {W X : Set E} {m : Set (Fin 3 → ℝ)} {x : E} {f : E → F}
    (h : IsLocalModel X W m x) (hf : IsPLEmbeddingOn W f) (hXW : X ⊆ W) (hx : x ∈ W) :
    IsLocalModel (f '' X) (f '' W) m (f x) := by
  obtain ⟨g, hg, hg0, hgW, hgn, hgX⟩ := h
  have hcW : IsCompact W := by
    obtain ⟨-, T, rfl, hT, -⟩ := hf
    exact hT.isCompact_biUnion fun s _ ↦ s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  refine ⟨f ∘ g, isPLEmbeddingOn_comp hf hg (mapsTo_iff_image_subset.2 hgW), by simp [hg0],
    (image_comp f g _).symm ▸ image_mono hgW, ?_, fun p hp => ?_⟩
  · obtain ⟨U, hUo, hxU, hU⟩ := mem_nhdsWithin.1 hgn
    have hcl : IsClosed (f '' (W \ U)) :=
      ((hcW.diff hUo).image_of_continuousOn (hf.continuousOn.mono sdiff_subset)).isClosed
    have hxn : f x ∉ f '' (W \ U) := by
      rintro ⟨z, hz, hzx⟩
      exact hz.2 (hf.1 hz.1 hx hzx ▸ hxU)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hcl.isOpen_compl.mem_nhds hxn)]
      with y hy hy'
    obtain ⟨z, hz, rfl⟩ := hy
    have hzU : z ∈ U := by
      by_contra hne
      exact hy' ⟨z, ⟨hz, hne⟩, rfl⟩
    rw [image_comp]
    exact mem_image_of_mem f (hU ⟨hzU, hz⟩)
  · rw [Function.comp_apply, hf.1.mem_image_iff hXW (hgW (mem_image_of_mem g hp)), hgX p hp]

/-- Every point having a model chart, the set is locally flat. -/
theorem isLocallyFlatInHyperplane_of_isLocalModel {W X : Set E}
    (h : ∀ x ∈ X, ∃ m, IsLocalModel X W m x) : IsLocallyFlatInHyperplane X W := fun x hx => by
  obtain ⟨m, g, hg, hg0, hgW, hgn, hgX⟩ := h x hx
  exact ⟨g, hg, hg0, hgW, hgn, fun p hp hpX => ((hgX p hp).1 hpX).1⟩

open Canon

/-- The PL homeomorphisms of `ℝ⁴`. -/
def IsPLAut (e : (Fin 4 → ℝ) ≃ (Fin 4 → ℝ)) : Prop :=
  IsPiecewiseAffineOn e univ ∧ IsPiecewiseAffineOn e.symm univ

/-- Composites of PL homeomorphisms are ones. -/
theorem IsPLAut.trans {e e' : (Fin 4 → ℝ) ≃ (Fin 4 → ℝ)} (he : IsPLAut e) (he' : IsPLAut e') :
    IsPLAut (e.trans e') :=
  ⟨he'.1.comp he.1 (mapsTo_univ _ _), he.2.comp he'.2 (mapsTo_univ _ _)⟩

/-- The inverse of a PL homeomorphism is one. -/
theorem IsPLAut.symm {e : (Fin 4 → ℝ) ≃ (Fin 4 → ℝ)} (he : IsPLAut e) : IsPLAut e.symm :=
  ⟨he.2, he.1⟩

/-- Near `x` the set `X` is, up to a PL homeomorphism of `ℝ⁴` taking `x` to `0`, the set `C × 0`. -/
def HasGerm (X : Set (Fin 4 → ℝ)) (x : Fin 4 → ℝ) (C : Set (Fin 3 → ℝ)) : Prop :=
  ∃ e : (Fin 4 → ℝ) ≃ (Fin 4 → ℝ), IsPLAut e ∧ e x = 0 ∧
    ∀ᶠ y in 𝓝 x, y ∈ X ↔ e y ∈ flat C

/-- A PL homeomorphism of space carries germs along. -/
theorem HasGerm.comap {X Y : Set (Fin 4 → ℝ)} {x : Fin 4 → ℝ} {C : Set (Fin 3 → ℝ)}
    {e : (Fin 4 → ℝ) ≃ (Fin 4 → ℝ)} (he : IsPLAut e) (h : HasGerm Y (e x) C)
    (hX : ∀ᶠ y in 𝓝 x, y ∈ X ↔ e y ∈ Y) : HasGerm X x C := by
  obtain ⟨e', he', hx', hY⟩ := h
  refine ⟨e.trans e', he.trans he', by simpa using hx', ?_⟩
  have hcont : ContinuousAt e x := (continuousOn_univ.1 he.1.1).continuousAt
  filter_upwards [hX, hcont.eventually hY] with y hy hy'
  rw [hy, hy', Equiv.trans_apply]

/-- A germ on a cone gives a model chart by that cone cut off by the cube. -/
theorem HasGerm.isLocalModel {W X : Set (Fin 4 → ℝ)} {x : Fin 4 → ℝ} {C m : Set (Fin 3 → ℝ)}
    (h : HasGerm X x C) (hcone : ∀ r : ℝ, 0 < r → ∀ q, r • q ∈ C ↔ q ∈ C)
    (hm : ∀ q ∈ Icc (-1 : Fin 3 → ℝ) 1, q ∈ m ↔ q ∈ C) (hW : W ∈ 𝓝 x) :
    IsLocalModel X W m x := by
  obtain ⟨e, he, hex, hX⟩ := h
  have hc : ContinuousAt e.symm 0 := (continuousOn_univ.1 he.2.1).continuousAt
  have h0 : e.symm 0 = x := by rw [← hex, Equiv.symm_apply_apply]
  obtain ⟨V, hV, hVo, hxV⟩ := mem_nhds_iff.1 (Filter.inter_mem hW hX)
  obtain ⟨ρ, hρ, hρV⟩ := Metric.mem_nhds_iff.1
    (hc.preimage_mem_nhds (h0.symm ▸ hVo.mem_nhds hxV))
  set r : ℝ := ρ / 2 with hr
  have hrpos : 0 < r := by positivity
  have hsmall : ∀ p ∈ Icc (-1 : Fin 4 → ℝ) 1, e.symm (r • p) ∈ V := fun p hp => by
    refine hρV (mem_ball_zero_iff.2 ?_)
    have hn : ‖p‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i =>
      abs_le.2 ⟨hp.1 i, hp.2 i⟩
    rw [norm_smul, Real.norm_of_nonneg hrpos.le]
    nlinarith
  set g : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun p => e.symm (r • p) with hg
  have hga : IsPiecewiseAffineOn g univ :=
    he.2.comp (isPiecewiseAffineOn_continuousAffineMap
      (r • ContinuousLinearMap.id ℝ (Fin 4 → ℝ)).toContinuousAffineMap univ) (mapsTo_univ _ _)
  have hgi : Function.Injective g :=
    e.symm.injective.comp (smul_right_injective _ hrpos.ne')
  refine ⟨g, Canon.GluingSpines.isPLEmbeddingOn_of_injOn (isCompactPolyhedron_Icc _ _)
    (hga.mono (subset_univ _)) hgi.injOn, by simp [g, h0], ?_, ?_, fun p hp => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (hV (hsmall p hp)).1
  · refine mem_nhdsWithin_of_mem_nhds ?_
    have hec : ContinuousAt (fun y => r⁻¹ • e y) x :=
      ((continuousOn_univ.1 he.1.1).continuousAt).const_smul r⁻¹
    have hcube : Icc (-1 : Fin 4 → ℝ) 1 ∈ 𝓝 (0 : Fin 4 → ℝ) :=
      Filter.mem_of_superset (Metric.closedBall_mem_nhds _ one_pos) fun p hp => by
        rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one] at hp
        exact ⟨fun i => (abs_le.1 (hp i)).1, fun i => (abs_le.1 (hp i)).2⟩
    filter_upwards [hec.preimage_mem_nhds (by simpa [hex] using hcube)] with y hy
    exact ⟨_, hy, by simp [g, hrpos.ne']⟩
  · change e.symm (r • p) ∈ X ↔ _
    have hXp : e.symm (r • p) ∈ X ↔ e (e.symm (r • p)) ∈ flat C := (hV (hsmall p hp)).2
    rw [hXp, Equiv.apply_symm_apply]
    have hq : ![(r • p) 0, (r • p) 1, (r • p) 2] = r • ![p 0, p 1, p 2] := by
      ext i; fin_cases i <;> simp
    have hqc : ![p 0, p 1, p 2] ∈ Icc (-1 : Fin 3 → ℝ) 1 := by
      constructor <;> intro i <;> fin_cases i
      · simpa using hp.1 0
      · simpa using hp.1 1
      · simpa using hp.1 2
      · simpa using hp.2 0
      · simpa using hp.2 1
      · simpa using hp.2 2
    simp only [flat, mem_ofPred_eq, init_eq, hm _ hqc]
    rw [hq, hcone r hrpos]
    simp [hrpos.ne']

end HandleCalculus.Shadow
