import Canon.Lemmas.Manifold.CodimensionZero
import Canon.Lemmas.Sutured.GeneratorSpinc.ExistsUnique
import Canon.Lemmas.SymmetricProduct.Basic
import Canon.Sutured.GeneratorSpinc
import Canon.Sutured.Models.FourSutures.Spinc
import Canon.Sutured.Models.ShellGenerators
import Canon.Sutured.Spinc.Sanity

/-!
# Tests for the `Spin^c` structure of a generator

The diagram of the ball without circles has one generator, the empty tuple, whose structure is
the class of the field of the diagram and no other.  A diagram of the shell `S² × I` with one
circle of each kind has two generators, each with a structure obtained by cancelling the two zeros
in a ball about its trajectory.  The two generators of a diagram of the solid torus with four
longitudinal sutures have different structures.  Every generator of every diagram has exactly one
structure.  A chart ball has to stay off the boundary.
-/

namespace Sutured.Test

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

/-- The empty tuple, as a point of `Sym^0`. -/
def emptyTuple : ballDiagram.SymProduct :=
  SymmetricProductSpace.mk (Fin.elim0 : Fin 0 → ℂ)

theorem eq_emptyTuple (x : ballDiagram.SymProduct) : x = emptyTuple :=
  Subsingleton.elim (α := Sym ℂ 0) _ _

/-- Example: the generator of the diagram of the ball. -/
def ballGenerator : ballDiagram.Generator :=
  ⟨emptyTuple, ⟨Fin.elim0, fun k => k.elim0, rfl⟩, ⟨Fin.elim0, fun k => k.elim0, rfl⟩⟩

/-- There is exactly one generator. -/
theorem eq_ballGenerator (x : ballDiagram.Generator) : x = ballGenerator :=
  Subtype.ext ((eq_emptyTuple x.1).trans (eq_emptyTuple _).symm)

/-- The structure of the generator is the class of the field of the diagram, and only that. -/
theorem isGeneratorSpinc_iff (x : ballDiagram.Generator) (s : ballSutured.Spinc) :
    ballDiagram.IsGeneratorSpinc x s ↔ s = ballSpinc := by
  constructor
  · rintro ⟨p, B, c, -, -, -, -, v, hv, heq, rfl⟩
    have : v = ballFlow := funext fun q => heq q (fun h => (mem_iUnion.1 h).choose.elim0)
    subst this
    rfl
  · rintro rfl
    exact ⟨Fin.elim0, Fin.elim0, Fin.elim0, (eq_emptyTuple x.1).symm, fun k => k.elim0,
      fun k => k.elim0, fun k => k.elim0, ballFlow, isBoundaryCompatible_ballFlow,
      fun _ _ => rfl, rfl⟩

/-- A diagram without circles has a generator, the empty tuple. -/
theorem exists_generator_size_zero :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o) (D : BalancedDiagram γ),
        D.size = 0 ∧ Nonempty D.Generator :=
  ⟨ClosedBall 3, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    ballSutured, ballDiagram, rfl, ⟨ballGenerator⟩⟩

/-- Without circles the symmetric product is a point. -/
theorem exists_subsingleton_symProduct :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o) (D : BalancedDiagram γ),
        Nonempty D.Surface ∧ Subsingleton D.SymProduct :=
  ⟨ClosedBall 3, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    ballSutured, ballDiagram, inferInstanceAs (Nonempty ℂ), ⟨fun x y => (eq_emptyTuple x).trans (eq_emptyTuple y).symm⟩⟩

/-- Example: a round ball off the boundary of the half-space. -/
theorem isInteriorBall_halfSpace :
    BalancedDiagram.IsInteriorBall (M := EuclideanHalfSpace 3)
      {q | dist q.1 (!₂[2, 0, 0] : EuclideanSpace ℝ (Fin 3)) ≤ 1} :=
  ⟨OpenPartialHomeomorph.refl _, StructureGroupoid.id_mem_maximalAtlas _,
    ⟨!₂[2, 0, 0], by simp⟩, 1, one_pos, by simp, subset_univ _, by simp⟩

/-- A chart ball stays off the boundary. -/
theorem isInteriorBall_pos : ∀ B : Set (EuclideanHalfSpace 3),
    BalancedDiagram.IsInteriorBall (M := EuclideanHalfSpace 3) B → ∀ z ∈ B, 0 < z.1 0 := by
  rintro B ⟨e, he, c, r, -, hr, htgt, hB⟩ z hz
  obtain ⟨w, hw, hwz⟩ := hB ▸ hz
  by_contra hz0
  have hw0 : 0 < w.1 0 := by
    have h1 : |w.1 0 - c.1 0| ≤ dist w.1 c.1 := by
      rw [dist_eq_norm, ← Real.norm_eq_abs]
      exact PiLp.norm_apply_le (w.1 - c.1) 0
    have := (abs_le.1 (h1.trans hw)).1
    linarith
  have hbd : (𝓡∂ 3).IsBoundaryPoint z := by
    rw [ModelWithCorners.IsBoundaryPoint, extChartAt, chartAt_self_eq,
      frontier_range_modelWithCornersEuclideanHalfSpace]
    show (0 : ℝ) = z.1 0
    exact (le_antisymm (not_lt.1 hz0) z.2).symm
  have hzs : z ∈ e.source := hwz ▸ e.map_target (htgt hw)
  have hez : e z = w := hwz ▸ e.right_inv (htgt hw)
  have h := Manifold.mem_interior_extend_target_of_mem_maximalAtlas (n := ∞) (by simp) he
    (IsManifold.chart_mem_maximalAtlas z) hzs (mem_chart_source _ z)
    (show e.extend (𝓡∂ 3) z ∈ interior (e.extend (𝓡∂ 3)).target from
      e.mem_interior_extend_target (y := e z) (e.map_source hzs) (by
        rw [hez, interior_range_modelWithCornersEuclideanHalfSpace]; exact hw0))
  exact ((ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint z).1 hbd)
    (interior_mono ((chartAt _ z).extend_target_subset_range) h)

/-- Non-example: a set that meets the boundary. -/
theorem not_isInteriorBall_univ :
    ¬ BalancedDiagram.IsInteriorBall (M := EuclideanHalfSpace 3) univ := fun h => by
  simpa using isInteriorBall_pos univ h ⟨0, by simp⟩ (mem_univ _)

/-- Fields that agree outside no set are equal. -/
theorem eq_of_agreeOutside_empty : ∀ u w : ℝ → ℝ,
    BalancedDiagram.AgreeOutside u w (Fin.elim0 : Fin 0 → Set ℝ) → u = w := fun u w h =>
  funext fun q => h q fun hq => (mem_iUnion.1 hq).choose.elim0


variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- Tuples that differ by a permutation are one point of `Sym^d`, and no others are. -/
theorem symProduct_mk_eq_iff (D : BalancedDiagram γ) (p q : Fin D.size → D.Surface) :
    (SymmetricProductSpace.mk p : D.SymProduct) = SymmetricProductSpace.mk q ↔
      ∃ σ : Equiv.Perm (Fin D.size), q = p ∘ σ :=
  SymmetricProductSpace.mk_eq_mk_iff p q

/-- A generator consists of crossings that use every circle of either kind once. -/
theorem exists_crossings_of_generator (D : BalancedDiagram γ) (x : D.Generator) :
    ∃ (p : Fin D.size → D.Surface) (τ : Equiv.Perm (Fin D.size)),
      SymmetricProductSpace.mk p = (x : D.SymProduct) ∧
        ∀ k, p k ∈ range (D.lower k) ∧ p (τ k) ∈ range (D.upper k) := by
  obtain ⟨⟨p, hp, hpx⟩, ⟨q, hq, hqx⟩⟩ := x.2
  obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff p q).1 (hpx.trans hqx.symm)
  exact ⟨p, σ, hpx, fun k => ⟨hp k, hq k⟩⟩

/-- Crossings that use every circle once are a generator. -/
theorem exists_generator_of_crossings (D : BalancedDiagram γ) (p : Fin D.size → D.Surface)
    (τ : Equiv.Perm (Fin D.size)) (h : ∀ k, p k ∈ range (D.lower k) ∧ p (τ k) ∈ range (D.upper k)) :
    ∃ x : D.Generator, (x : D.SymProduct) = SymmetricProductSpace.mk p :=
  ⟨⟨SymmetricProductSpace.mk p, ⟨p, fun k => (h k).1, rfl⟩,
    ⟨p ∘ τ, fun k => (h k).2, ((SymmetricProductSpace.mk_eq_mk_iff p (p ∘ τ)).2 ⟨τ, rfl⟩).symm⟩⟩,
    rfl⟩

/-- With one circle of each kind the generators are as many as the crossings. -/
theorem card_generator_of_size_one (D : BalancedDiagram γ) (h : D.size = 1) :
    Nat.card D.Generator = Nat.card
      ↥(range (D.lower ⟨0, h ▸ Nat.one_pos⟩) ∩ range (D.upper ⟨0, h ▸ Nat.one_pos⟩)) := by
  have : Subsingleton (Fin D.size) := h ▸ (inferInstance : Subsingleton (Fin 1))
  set i : Fin D.size := ⟨0, h ▸ Nat.one_pos⟩
  symm
  refine Nat.card_eq_of_bijective (fun z => ⟨SymmetricProductSpace.mk fun _ => (z : D.Surface),
    ⟨fun _ => z, fun k => Subsingleton.elim i k ▸ z.2.1, rfl⟩,
    ⟨fun _ => z, fun k => Subsingleton.elim i k ▸ z.2.2, rfl⟩⟩) ⟨fun a b hab => ?_, fun x => ?_⟩
  · obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (congrArg Subtype.val hab)
    exact Subtype.ext (congrFun hσ i).symm
  · obtain ⟨p, τ, hx, hp⟩ := exists_crossings_of_generator D x
    refine ⟨⟨p i, (hp i).1, by simpa [Subsingleton.elim (τ i) i] using (hp i).2⟩, Subtype.ext ?_⟩
    exact (congrArg SymmetricProductSpace.mk (funext fun k => by rw [Subsingleton.elim k i])).trans hx

/-- The unordered tuples carry the quotient topology of the ordered ones. -/
theorem isQuotientMap_symProduct_mk (D : BalancedDiagram γ) :
    Topology.IsQuotientMap (SymmetricProductSpace.mk : (Fin D.size → D.Surface) → D.SymProduct) :=
  SymmetricProductSpace.isQuotientMap_mk

omit [CompactSpace M] in
/-- A smooth field has one trajectory through an interior point, followed backwards. -/
theorem tendsto_atBot_of_isMIntegralCurve {w : ∀ q : M, TangentSpace (𝓡∂ 3) q}
    (hw : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun q => (⟨q, w q⟩ : TangentBundle (𝓡∂ 3) M)))
    {c c' : ℝ → M} (hc : IsMIntegralCurve c w) (hint : ∀ t, (𝓡∂ 3).IsInteriorPoint (c t))
    (hc' : IsMIntegralCurveOn c' w (Iic 0)) (h0 : c' 0 = c 0) {a : M}
    (ha : Filter.Tendsto c' Filter.atBot (𝓝 a)) : Filter.Tendsto c Filter.atBot (𝓝 a) := by
  classical
  set g : ℝ → M := fun t => if t ≤ 0 then c' t else c t with hg
  have hl : ∀ t ∈ Iic (0 : ℝ), g t = c' t := fun t ht => if_pos ht
  have hr : ∀ t ∈ Ici (0 : ℝ), g t = c t := fun t ht => by
    rcases (show (0 : ℝ) ≤ t from ht).eq_or_lt with rfl | h
    · rw [hl 0 self_mem_Iic, h0]
    · exact if_neg (not_le.2 h)
  have hgc : IsMIntegralCurve g w := by
    rw [isMIntegralCurve_iff_isMIntegralCurveOn]
    intro t _
    have hL : t ∈ Iic (0 : ℝ) → HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 3) g (Iic (0 : ℝ)) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (w (g t))) := fun ht => by
      rw [hl t ht]
      exact (hc' t ht).congr_of_eventuallyEq (eventually_nhdsWithin_of_forall hl) (hl t ht)
    have hR : t ∈ Ici (0 : ℝ) → HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 3) g (Ici (0 : ℝ)) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (w (g t))) := fun ht => by
      rw [hr t ht]
      exact (hc t).hasMFDerivWithinAt.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall hr)
        (hr t ht)
    rcases lt_trichotomy t 0 with h | rfl | h
    · exact ((hL h.le).hasMFDerivAt (Iic_mem_nhds h)).hasMFDerivWithinAt
    · have := (hL self_mem_Iic).union (hR self_mem_Ici)
      rwa [Iic_union_Ici] at this
    · exact ((hR h.le).hasMFDerivAt (Ici_mem_nhds h)).hasMFDerivWithinAt
  have heq : c = g := isMIntegralCurve_eq_of_contMDiff (t₀ := 0) hint (hw.of_le (by simp)) hc hgc
    (by rw [hl 0 self_mem_Iic, h0])
  rw [heq]
  exact ha.congr' ((Filter.eventually_le_atBot 0).mono fun t ht => (hl t ht).symm)

omit [CompactSpace M] in
/-- A smooth field has one trajectory through an interior point, followed forwards. -/
theorem tendsto_atTop_of_isMIntegralCurve {w : ∀ q : M, TangentSpace (𝓡∂ 3) q}
    (hw : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun q => (⟨q, w q⟩ : TangentBundle (𝓡∂ 3) M)))
    {c c' : ℝ → M} (hc : IsMIntegralCurve c w) (hint : ∀ t, (𝓡∂ 3).IsInteriorPoint (c t))
    (hc' : IsMIntegralCurveOn c' w (Ici 0)) (h0 : c' 0 = c 0) {a : M}
    (ha : Filter.Tendsto c' Filter.atTop (𝓝 a)) : Filter.Tendsto c Filter.atTop (𝓝 a) := by
  classical
  set g : ℝ → M := fun t => if t ≤ 0 then c t else c' t with hg
  have hl : ∀ t ∈ Iic (0 : ℝ), g t = c t := fun t ht => if_pos ht
  have hr : ∀ t ∈ Ici (0 : ℝ), g t = c' t := fun t ht => by
    rcases (show (0 : ℝ) ≤ t from ht).eq_or_lt with rfl | h
    · rw [hl 0 self_mem_Iic, h0]
    · exact if_neg (not_le.2 h)
  have hgc : IsMIntegralCurve g w := by
    rw [isMIntegralCurve_iff_isMIntegralCurveOn]
    intro t _
    have hL : t ∈ Iic (0 : ℝ) → HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 3) g (Iic (0 : ℝ)) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (w (g t))) := fun ht => by
      rw [hl t ht]
      exact (hc t).hasMFDerivWithinAt.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall hl)
        (hl t ht)
    have hR : t ∈ Ici (0 : ℝ) → HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 3) g (Ici (0 : ℝ)) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (w (g t))) := fun ht => by
      rw [hr t ht]
      exact (hc' t ht).congr_of_eventuallyEq (eventually_nhdsWithin_of_forall hr) (hr t ht)
    rcases lt_trichotomy t 0 with h | rfl | h
    · exact ((hL h.le).hasMFDerivAt (Iic_mem_nhds h)).hasMFDerivWithinAt
    · have := (hL self_mem_Iic).union (hR self_mem_Ici)
      rwa [Iic_union_Ici] at this
    · exact ((hR h.le).hasMFDerivAt (Ici_mem_nhds h)).hasMFDerivWithinAt
  have heq : c = g := isMIntegralCurve_eq_of_contMDiff (t₀ := 0) hint (hw.of_le (by simp)) hc hgc
    (by rw [hl 0 self_mem_Iic])
  rw [heq]
  exact ha.congr' ((Filter.eventually_ge_atTop 0).mono fun t ht => (hr t ht).symm)

omit [CompactSpace M] [T2Space M] in
/-- A chart ball lies in the interior of the manifold. -/
theorem isInteriorPoint_of_mem_isInteriorBall {B : Set M} (hB : BalancedDiagram.IsInteriorBall B)
    {z : M} (hz : z ∈ B) : (𝓡∂ 3).IsInteriorPoint z := by
  obtain ⟨e, he, c, r, -, hr, htgt, rfl⟩ := hB
  obtain ⟨u, hu, rfl⟩ := hz
  have hu0 : 0 < u.1 0 := by
    have h1 : |u.1 0 - c.1 0| ≤ dist u.1 c.1 := by
      rw [dist_eq_norm, ← Real.norm_eq_abs]
      exact PiLp.norm_apply_le (u.1 - c.1) 0
    have := (abs_le.1 (h1.trans hu)).1
    linarith
  exact interior_mono ((chartAt _ _).extend_target_subset_range)
    (Manifold.mem_interior_extend_target_of_mem_maximalAtlas (n := ∞) (by simp) he
      (IsManifold.chart_mem_maximalAtlas _) (e.map_target (htgt hu)) (mem_chart_source _ _)
      (e.mem_interior_extend_target (y := e (e.symm u)) (e.map_source (e.map_target (htgt hu))) (by
        rw [e.right_inv (htgt hu), interior_range_modelWithCornersEuclideanHalfSpace]
        exact hu0)))

/-- The balls of a generator hold all `2d` zeros of the field: each has in its interior one zero of
index one and one of index two, so that outside them the field has no zero. -/
theorem exists_balls_cover_zeros (D : BalancedDiagram γ) (x : D.Generator) (s : γ.Spinc)
    (h : D.IsGeneratorSpinc x s) :
    ∃ (B : Fin D.size → Set M) (σ : Equiv.Perm (Fin D.size)) (τ : Equiv.Perm (Fin D.size))
      (v : ∀ q : M, TangentSpace (𝓡∂ 3) q) (hv : γ.IsBoundaryCompatible v),
      Pairwise (fun k l => Disjoint (B k) (B l)) ∧
        (∀ k, D.lowerZero (σ k) ∈ interior (B k) ∧ D.upperZero (τ k) ∈ interior (B k)) ∧
        (∀ q ∉ ⋃ k, B k, D.field q ≠ 0 ∧ v q = D.field q) ∧
        SuturedManifold.Spinc.mk γ v hv = s := by
  obtain ⟨p, B, c, hpx, hB, hdisj, hc, v, hv, hvw, hs⟩ := h
  obtain ⟨⟨a, ha, hax⟩, ⟨b, hb, hbx⟩⟩ := x.2
  obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff a p).1 (hax.trans hpx.symm)
  obtain ⟨τ, hτ⟩ := (SymmetricProductSpace.mk_eq_mk_iff b (a ∘ σ)).1 (hbx.trans hpx.symm)
  obtain ⟨hsmooth, -, -, hzero, -⟩ := D.isGradientLike
  have hint : ∀ k t, (𝓡∂ 3).IsInteriorPoint (c k t) := fun k t =>
    isInteriorPoint_of_mem_isInteriorBall (hB k)
      (interior_subset ((hc k).2.2 (subset_closure (mem_range_self t))))
  have hmem : ∀ k, D.lowerZero (σ k) ∈ interior (B k) ∧ D.upperZero (τ k) ∈ interior (B k) := by
    intro k
    obtain ⟨hck, hck0, hcl⟩ := hc k
    have hl : D.inclusion (a (σ k)) ∈ D.inclusion '' range (D.lower (σ k)) :=
      mem_image_of_mem _ (ha (σ k))
    rw [D.range_lower] at hl
    obtain ⟨-, c₁, h₁, h₁0, h₁t⟩ := hl
    have hu : D.inclusion (b (τ k)) ∈ D.inclusion '' range (D.upper (τ k)) :=
      mem_image_of_mem _ (hb (τ k))
    rw [D.range_upper] at hu
    obtain ⟨-, c₂, h₂, h₂0, h₂t⟩ := hu
    refine ⟨hcl ?_, hcl ?_⟩
    · exact mem_closure_of_tendsto
        (tendsto_atBot_of_isMIntegralCurve hsmooth hck (hint k) h₁ (h₁0.trans hck0.symm) h₁t)
        (Filter.Eventually.of_forall fun t => mem_range_self t)
    · exact mem_closure_of_tendsto
        (tendsto_atTop_of_isMIntegralCurve hsmooth hck (hint k) h₂
          (h₂0.trans ((congrArg D.inclusion (congrFun hτ k)).symm.trans hck0.symm)) h₂t)
        (Filter.Eventually.of_forall fun t => mem_range_self t)
  refine ⟨B, σ, τ, v, hv, hdisj, hmem, fun q hq => ⟨fun h0 => hq ?_, hvw q hq⟩, hs⟩
  rcases (hzero q).1 h0 with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact mem_iUnion.2 ⟨σ.symm i, interior_subset (by simpa using (hmem (σ.symm i)).1)⟩
  · exact mem_iUnion.2 ⟨τ.symm i, interior_subset (by simpa using (hmem (τ.symm i)).2)⟩

/-- Outside the balls the field of a generator's class is that of the diagram, not its opposite:
the class exists in the ball, where `R₊` has points off the annulus. -/
theorem exists_isGeneratorSpinc_rPlus :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o) (D : BalancedDiagram γ)
      (x : D.Generator) (s : γ.Spinc), D.IsGeneratorSpinc x s ∧
        (γ.rPlus \ γ.annuli).Nonempty :=
  ⟨ClosedBall 3, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    ballSutured, ballDiagram, ballGenerator, ballSpinc, (isGeneratorSpinc_iff _ _).2 rfl,
    band (1, 2), (band_mem_cap_one _).2 one_le_two, fun h => by
      obtain ⟨i, p, hp, e⟩ := mem_iUnion.1 h
      have h2 : p.2 = 2 := congrArg Prod.snd (band_injective e)
      linarith [(show p.2 ∈ Icc (-1 : ℝ) 1 from hp).2]⟩

/-- In `Sym²` the pair `(0, 1)` is the pair `(1, 0)` and is not the pair `(0, 0)`. -/
theorem symProduct_two_swap :
    (SymmetricProductSpace.mk ![(0 : ℂ), 1] : SymmetricProductSpace ℂ 2) =
        SymmetricProductSpace.mk ![1, 0] ∧
      (SymmetricProductSpace.mk ![(0 : ℂ), 1] : SymmetricProductSpace ℂ 2) ≠
        SymmetricProductSpace.mk ![0, 0] := by
  refine ⟨(SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨Equiv.swap 0 1, ?_⟩, fun h => ?_⟩
  · funext k
    fin_cases k <;> simp
  · obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 h
    have h0 : ∀ k : Fin 2, (![0, 0] : Fin 2 → ℂ) k = 0 := fun k => by fin_cases k <;> rfl
    have := congrFun hσ (σ.symm 1)
    simp [h0] at this

/-- `Sym^d` of the surface is a manifold of complex dimension `d`, whose charts are read off the
coefficients of the monic polynomial with the points as roots. -/
theorem isManifold_symProduct (D : BalancedDiagram γ) [Nonempty D.Surface] :
    IsManifold 𝓘(ℝ, Fin D.size → ℂ) ∞ D.SymProduct :=
  inferInstance

open Shell in
/-- A diagram with one circle of each kind can have two generators, which are different points of
`Sym¹`. -/
theorem exists_nontrivial_symProduct :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o) (D : BalancedDiagram γ),
        D.size = 1 ∧ Nontrivial D.SymProduct ∧ Nontrivial D.Generator := by
  have h : |(1 : ℝ)| ≠ |(0 : ℝ)| := by norm_num
  obtain ⟨x, hx⟩ := exists_generator_crossed h (σ := 1) (one_pow 2)
  obtain ⟨y, hy⟩ := exists_generator_crossed h (σ := -1) (by norm_num)
  exact ⟨Shell, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    sutures, diagram 1 0 h, rfl, ⟨x.1, y.1, fun he => mk_crossing_ne h ((hx.symm.trans he).trans hy)⟩,
    ⟨x, y, fun he => mk_crossing_ne h ((hx.symm.trans (congrArg Subtype.val he)).trans hy)⟩⟩

open Shell in
/-- Computed value: the crossed diagram of the shell, with one circle of each kind, has two
generators, one for each crossing. -/
theorem exists_card_generator_eq_two :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o) (D : BalancedDiagram γ),
        D.size = 1 ∧ Nat.card D.Generator = 2 := by
  have h : |(1 : ℝ)| ≠ |(0 : ℝ)| := by norm_num
  obtain ⟨x, hx⟩ := exists_generator_crossed h (σ := 1) (one_pow 2)
  obtain ⟨y, hy⟩ := exists_generator_crossed h (σ := -1) (by norm_num)
  refine ⟨Shell, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    sutures, diagram 1 0 h, rfl, Nat.card_eq_two_iff.2 ⟨x, y, fun he =>
      mk_crossing_ne h ((hx.symm.trans (congrArg Subtype.val he)).trans hy), ?_⟩⟩
  refine eq_univ_of_forall fun z => ?_
  obtain ⟨σ, hσ, hz⟩ := eq_crossing_of_generator h z
  rcases sq_eq_one_iff.1 hσ with rfl | rfl
  · exact Or.inl (Subtype.ext (hz.trans hx.symm))
  · exact Or.inr (Subtype.ext (hz.trans hy.symm))

/-- `x ↦ s(x)` is a map: every generator of every diagram has one `Spin^c` structure and no other,
whatever crossings, trajectories, balls and field are used. -/
theorem forall_existsUnique_isGeneratorSpinc (D : BalancedDiagram γ) (x : D.Generator) :
    ∃! s, D.IsGeneratorSpinc x s :=
  D.existsUnique_isGeneratorSpinc x

open Shell in
/-- Every generator of the crossed diagram of the shell has a `Spin^c` structure. -/
theorem forall_exists_isGeneratorSpinc_crossed {a : ℝ} (h : |a| ≠ |(0 : ℝ)|)
    (x : (diagram a 0 h).Generator) : ∃ s, (diagram a 0 h).IsGeneratorSpinc x s := by
  obtain ⟨σ, hσ, hx⟩ := eq_crossing_of_generator h x
  exact isGeneratorSpinc_crossed h hσ x hx

open Shell in
/-- A diagram with circles can have a generator with a `Spin^c` structure. -/
theorem exists_isGeneratorSpinc_size_one :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o) (D : BalancedDiagram γ)
      (x : D.Generator) (s : γ.Spinc), D.size = 1 ∧ D.IsGeneratorSpinc x s := by
  have h : |(1 : ℝ)| ≠ |(0 : ℝ)| := by norm_num
  obtain ⟨x, s, hs⟩ := exists_isGeneratorSpinc_crossed h
  exact ⟨Shell, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    sutures, diagram 1 0 h, x, s, rfl, hs⟩

/-- Example: the solid torus with four longitudinal sutures has a diagram with one circle of each
kind and two crossings, at the points `i` and `-i` of the core, whose structures differ. -/
theorem exists_generators_spinc_ne :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o) (D : BalancedDiagram γ)
      (x y : D.Generator) (s : γ.Spinc),
        D.size = 1 ∧ D.IsGeneratorSpinc x s ∧ ¬ D.IsGeneratorSpinc y s :=
  ⟨Manifold3.SolidTorus, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    _, FourSutures.sutures, FourSutures.exists_generators_spinc_ne⟩

end

end Sutured.Test
