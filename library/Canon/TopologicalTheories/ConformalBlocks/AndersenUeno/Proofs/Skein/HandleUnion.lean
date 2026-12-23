/-
The space and the figure of a handle beside a cylinder.
-/
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Skein.CylinderCoordinates
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Skein.GlueingUnion
import Canon.Lemmas.DGGPR.LawsHold.UnionCylinder
import Canon.Lemmas.Manifold.SumCollar
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.Proofs.Union

/-!
# A handle beside a cylinder

The space of a handle of a glueing `G` and a cylinder over a surface `T` form together the space
of a handle of the glueing of the disjoint union, and the figure of that handle consists of the
figure of the handle of `G` and the vertical ribbons of the cylinder.

## Main results

* `FarTopology.ConformalBlocks.IsHandleMap.sumInl`,
  `FarTopology.ConformalBlocks.IsHandleMap.sumInr`: the space.
* `FarTopology.ConformalBlocks.handleFigure_sumInl`,
  `FarTopology.ConformalBlocks.handleFigure_sumInr`: the figure.
-/

open BordismB BordismB.MarkedSurface CategoryTheory DGGPR MonoidalCategory Set
open DefectTQFT.MappingCylinder
open scoped Manifold ContDiff

noncomputable section

universe u

namespace FarTopology.ConformalBlocks

variable {C : Type u}

/-- Framing vectors of a disjoint union and of its parts differ by positive factors: the kept
points of the union span the rays of those of the parts. -/
theorem sameRays_sum_decorate {S T : MarkedSurface} (δ : SurfaceDecoration S)
    (δT : SurfaceDecoration T) (δU : SurfaceDecoration (S.union T)) {col : S.points → C}
    {colT : T.points → C} {colU : (S.union T).points → C} {K : Set S.points} {KT : Set T.points}
    {KU : Set (S.union T).points} (hl : ∀ x ∈ K, colU (S.sumInl T x) = col x)
    (hr : ∀ y ∈ KT, colU (S.sumInr T y) = colT y) (hKl : ∀ x, S.sumInl T x ∈ KU ↔ x ∈ K)
    (hKr : ∀ y, S.sumInr T y ∈ KU ↔ y ∈ KT) :
    SameRays ((δ.decorate col K).sum (δT.decorate colT KT)).marks
      (δU.decorate colU KU).marks := by
  have keyl : ∀ x : S.points, ∃ a : ℝ, 0 < a ∧
      ((δU (S.sumInl T x)).1 : EuclideanSpace ℝ (Fin 2)) = a • (δ x).1 := fun x => by
    obtain ⟨hv, e⟩ := (δU (S.sumInl T x)).2
    obtain ⟨hw, e'⟩ := (δ x).2
    exact exists_pos_smul_of_ray_eq hv hw (e.trans e'.symm)
  have keyr : ∀ y : T.points, ∃ a : ℝ, 0 < a ∧
      ((δU (S.sumInr T y)).1 : EuclideanSpace ℝ (Fin 2)) = a • (δT y).1 := fun y => by
    obtain ⟨hv, e⟩ := (δU (S.sumInr T y)).2
    obtain ⟨hw, e'⟩ := (δT y).2
    exact exists_pos_smul_of_ray_eq hv hw (e.trans e'.symm)
  refine ⟨?_, ?_⟩
  · rintro _ (⟨_, ⟨x, hx, rfl⟩, rfl⟩ | ⟨_, ⟨y, hy, rfl⟩, rfl⟩)
    · obtain ⟨a, ha, e⟩ := keyl x
      exact ⟨_, ⟨S.sumInl T x, (hKl x).2 hx, rfl⟩, rfl, rfl, hl x hx, a, ha, e⟩
    · obtain ⟨a, ha, e⟩ := keyr y
      exact ⟨_, ⟨S.sumInr T y, (hKr y).2 hy, rfl⟩, rfl, rfl, hr y hy, a, ha, e⟩
  · rintro _ ⟨⟨x | y, h⟩, hK, rfl⟩
    · obtain ⟨a, ha, e⟩ := keyl ⟨x, Finset.inl_mem_disjSum.1 h⟩
      exact ⟨_, Or.inl ⟨_, ⟨⟨x, Finset.inl_mem_disjSum.1 h⟩, (hKl ⟨x, _⟩).1 hK, rfl⟩, rfl⟩, rfl,
        rfl,
        (hl _ ((hKl ⟨x, _⟩).1 hK)).symm, a⁻¹, inv_pos.2 ha,
        (inv_smul_smul₀ ha.ne' _).symm.trans (congrArg (a⁻¹ • ·) e.symm)⟩
    · obtain ⟨a, ha, e⟩ := keyr ⟨y, Finset.inr_mem_disjSum.1 h⟩
      exact ⟨_, Or.inr ⟨_, ⟨⟨y, Finset.inr_mem_disjSum.1 h⟩, (hKr ⟨y, _⟩).1 hK, rfl⟩, rfl⟩, rfl,
        rfl,
        (hr _ ((hKr ⟨y, _⟩).1 hK)).symm, a⁻¹, inv_pos.2 ha,
        (inv_smul_smul₀ ha.ne' _).symm.trans (congrArg (a⁻¹ • ·) e.symm)⟩

/-- **The figure of a handle carried into a larger space**: if coordinates `j'` have the arc of `j`
followed by `ι`, and the vertical ribbons in them are those of `j` followed by `ι` beside further
ribbons `R`, then so is the figure of the handle. -/
theorem handleFigure_eq_map_union [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C]
    {D D' : DecoratedSurface C} {Z Z' : Type} [TopologicalSpace Z]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) Z] [TopologicalSpace Z']
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) Z'] {ι : Z → Z'}
    (hι : MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ι) {j : ℝ → D.surface.carrier → Z}
    {P Q : ℂ → D.surface.carrier} {j' : ℝ → D'.surface.carrier → Z'}
    {P' Q' : ℂ → D'.surface.carrier}
    (hd : ∀ t ∈ Ioo (0 : ℝ) 2,
      MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) (arcMap j P Q) (t, 0))
    (harc : arcMap j' P' Q' = ι ∘ arcMap j P Q) (R : BordismFigure C Z') (hR : R.2 = ∅)
    (hv : (verticalFigure D' j').1 = ((verticalFigure D j).map ι).1 ∪ R.1) {V V' : C}
    (φ : V ⟶ V'ᘁ) :
    handleFigure D' j' P' Q' φ = (((handleFigure D j P Q φ).map ι).1 ∪ R.1,
      ((handleFigure D j P Q φ).map ι).2 ∪ R.2) := by
  have hkey : ∀ χ : ℝ × ℂ → Z', χ = ι ∘ arcMap j P Q →
      ∀ t ∈ Ioo (0 : ℝ) 2, ∀ (a b e : ℝ) (X : C),
      (⟨ι (arcMap j P Q (t, 0)),
          mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ι (arcMap j P Q (t, 0))
            (a • mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) (arcMap j P Q) (t, 0) (1, 0)),
          mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ι (arcMap j P Q (t, 0))
            (b • mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) (arcMap j P Q) (t, 0) (0, 1) +
              e • mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) (arcMap j P Q) (t, 0) (1, 0)), X⟩ :
          Σ y : Z', TangentSpace (𝓡∂ (2 + 1)) y × TangentSpace (𝓡∂ (2 + 1)) y × C) =
        ⟨χ (t, 0), a • mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) χ (t, 0) (1, 0),
          b • mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) χ (t, 0) (0, 1) +
            e • mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) χ (t, 0) (1, 0), X⟩ := by
    rintro _ rfl t ht a b e X
    rw [mfderiv_comp (t, 0) (hι _) (hd t ht)]
    refine congrArg (Sigma.mk _) (Prod.ext ?_ (Prod.ext ?_ rfl)) <;>
      simp only [map_add, map_smul] <;> rfl
  have h₁ : Ioc (0 : ℝ) (1 / 3) ⊆ Ioo 0 2 := Ioc_subset_Ioo_right (by norm_num)
  have h₂ : Ico (2 / 3 : ℝ) 2 ⊆ Ioo 0 2 := Ico_subset_Ioo_left (by norm_num)
  refine Prod.ext ?_ ?_
  · simp only [handleFigure, BordismFigure.map, image_union] at hv ⊢
    rw [hv]
    refine Eq.trans ?_ (union_right_comm _ _ _)
    refine congrArg₂ (· ∪ ·) ?_ ?_
    · refine Eq.trans ?_ (union_right_comm _ _ _)
      refine congrArg₂ (· ∪ ·) rfl (Set.ext fun z => ⟨?_, ?_⟩)
      · rintro ⟨t, ht, a, ha, b, hb, e, rfl⟩
        exact ⟨_, ⟨t, ht, a, ha, b, hb, e, rfl⟩, hkey _ harc t (h₁ ht) a b e V⟩
      · rintro ⟨_, ⟨t, ht, a, ha, b, hb, e, rfl⟩, rfl⟩
        exact ⟨t, ht, a, ha, b, hb, e, hkey _ harc t (h₁ ht) a b e V⟩
    · refine Set.ext fun z => ⟨?_, ?_⟩
      · rintro ⟨t, ht, a, ha, b, hb, e, rfl⟩
        exact ⟨_, ⟨t, ht, a, ha, b, hb, e, rfl⟩, hkey _ harc t (h₂ ht) (-a) b e V'⟩
      · rintro ⟨_, ⟨t, ht, a, ha, b, hb, e, rfl⟩, rfl⟩
        exact ⟨t, ht, a, ha, b, hb, e, hkey _ harc t (h₂ ht) (-a) b e V'⟩
  · rw [hR, union_empty]
    refine Set.ext fun w => ⟨?_, ?_⟩
    · rintro ⟨hw, ρ, hρ, hb, hm⟩
      exact ⟨(_, w.2), ⟨hw, ρ, fun _ => rfl, hb, hm⟩,
        Prod.ext (funext fun x => ((hρ x).trans (congrFun harc _)).symm) rfl⟩
    · rintro ⟨u, ⟨hu, hs⟩, rfl⟩
      refine ⟨hu, ?_⟩
      obtain ⟨ρ, hρ, hb, hm⟩ := hs.comp_left ι
      exact ⟨ρ, fun x => (hρ x).trans (congrFun harc _).symm, hb, hm⟩

section Left

variable {S S' T : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {c' : Module.RaySpace (TangentSpace (𝓡 2) (S.sumInl T p : (S.union T).surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (S.sumInl T q : (S.union T).surface.carrier))}
  {G : S.Glueing p q c S'}
  (G' : (S.union T).Glueing (S.sumInl T p) (S.sumInl T q) c' (S'.union T))
  {W : BordismB S.surface S'.surface}
  {N : BordismB T.surface T.surface}
  {P Q : ℂ → S.surface.carrier}
  {j : ℝ → S.surface.carrier → W.carrier} {k : ℝ → T.surface.carrier → N.carrier}

/-- **A handle beside a cylinder is a handle of the disjoint union.** -/
theorem IsHandleMap.sumInl (hG : ∀ y, G'.collapse y = Sum.map G.collapse id y)
    (hj : IsHandleMap G W P Q j) (hk : IsCylinderCoordinates N k) :
    IsHandleMap G' (W.sum N) (Sum.inl ∘ P) (Sum.inl ∘ Q) fun t => Sum.map (j t) (k t) := by
  obtain ⟨hD, hjc, hjs, hiff, hreg, harc, ⟨ε, hε, hin⟩, ⟨ε', hε', hout⟩, hopen⟩ := hj
  obtain ⟨η, hη, hkin⟩ := hk.eq_inCollar
  obtain ⟨η', hη', hkout⟩ := hk.eq_outCollar
  have hseam := range_seam_of_sumInl G G' hG
  refine ⟨hD.sumInl G G' hG, ?_, ?_, ?_, ?_, fun v hv => ?_, ⟨min ε η, lt_min hε hη, ?_⟩,
    ⟨min ε' η', lt_min hε' hη', ?_⟩, ?_⟩
  · -- continuity
    set π : ℝ → ℝ := fun t => (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) with hπ'
    have hπ : ∀ {A : Type} [TopologicalSpace A],
        Continuous fun v : ℝ × A => (π v.1, v.2) := fun {A} _ =>
      (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd
    have hj' : Continuous fun v : ℝ × S.surface.carrier => Function.uncurry j (π v.1, v.2) :=
      hjc.comp_continuous hπ fun v => ⟨(projIcc 0 1 zero_le_one v.1).2, trivial⟩
    refine ((hj'.sumMap hk.continuous).comp
      (Diffeomorph.prodSumDistrib (𝓡 2) 𝓘(ℝ, ℝ) S.surface.carrier T.surface.carrier ℝ
        ∞).continuous).continuousOn.congr fun v hv => ?_
    obtain ⟨t, x | y⟩ := v
    · show Sum.inl (j t x) = Sum.inl (j (π t) x)
      rw [show π t = t from congrArg Subtype.val (projIcc_of_mem zero_le_one hv.1)]
    · rfl
  · rintro (w | w) -
    · obtain ⟨⟨t, x⟩, ht, e⟩ := hjs (mem_univ w)
      exact ⟨(t, Sum.inl x), ⟨ht.1, trivial⟩, congrArg Sum.inl e⟩
    · obtain ⟨⟨t, y⟩, ht, e⟩ := hk.surjOn (mem_univ w)
      exact ⟨(t, Sum.inr y), ⟨ht.1, trivial⟩, congrArg Sum.inr e⟩
  · rintro t ht t' ht' (x | y) (x' | y')
    · refine (Sum.inl_injective.eq_iff.trans (hiff t ht t' ht' x x')).trans ⟨?_, ?_⟩
      · rintro (⟨e₁, e₂⟩ | ⟨e₁, e₂, z, hz, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩)
        exacts [Or.inl ⟨e₁, congrArg Sum.inl e₂⟩,
          Or.inr ⟨e₁, e₂, z, hz, Or.inl ⟨congrArg Sum.inl h₁, congrArg Sum.inl h₂⟩⟩,
          Or.inr ⟨e₁, e₂, z, hz, Or.inr ⟨congrArg Sum.inl h₁, congrArg Sum.inl h₂⟩⟩]
      · rintro (⟨e₁, e₂⟩ | ⟨e₁, e₂, z, hz, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩)
        exacts [Or.inl ⟨e₁, Sum.inl_injective e₂⟩,
          Or.inr ⟨e₁, e₂, z, hz, Or.inl ⟨Sum.inl_injective h₁, Sum.inl_injective h₂⟩⟩,
          Or.inr ⟨e₁, e₂, z, hz, Or.inr ⟨Sum.inl_injective h₁, Sum.inl_injective h₂⟩⟩]
    · refine iff_of_false Sum.inl_ne_inr ?_
      rintro (⟨-, e⟩ | ⟨-, -, z, -, ⟨-, e⟩ | ⟨e, -⟩⟩)
      exacts [Sum.inl_ne_inr e, Sum.inr_ne_inl e, Sum.inr_ne_inl e]
    · refine iff_of_false Sum.inr_ne_inl ?_
      rintro (⟨-, e⟩ | ⟨-, -, z, -, ⟨e, -⟩ | ⟨-, e⟩⟩)
      exacts [Sum.inr_ne_inl e, Sum.inr_ne_inl e, Sum.inr_ne_inl e]
    · refine Sum.inr_injective.eq_iff.trans ⟨fun e => ?_, ?_⟩
      · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1
          (hk.injOn (x₁ := (t, y)) ⟨ht, trivial⟩ (x₂ := (t', y')) ⟨ht', trivial⟩ e)
        exact Or.inl ⟨e₁, congrArg Sum.inr e₂⟩
      · rintro (⟨rfl, e⟩ | ⟨-, -, z, -, ⟨e, -⟩ | ⟨-, e⟩⟩)
        · rw [Sum.inr_injective e]
        all_goals exact absurd e Sum.inr_ne_inl
  · rintro t ht v
    have hF : Function.uncurry (fun t => Sum.map (j t) (k t)) =
        Sum.map (Function.uncurry j) (Function.uncurry k) ∘
          (Diffeomorph.prodSumDistrib (𝓡 2) 𝓘(ℝ, ℝ) S.surface.carrier T.surface.carrier ℝ ∞) :=
      funext (by rintro ⟨t, x | y⟩ <;> rfl)
    refine hF ▸ IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) (W.sum N).carrier
      (Diffeomorph.isLocalDiffeomorph _ (t, v)) ?_
    rcases v with x | y
    exacts [isLocalDiffeomorphAt_sumMap_inl_iff.2 (hreg t ht x),
      isLocalDiffeomorphAt_sumMap_inr_iff.2 (hk.regular t ht y)]
  · have e : arcMap (fun t => Sum.map (j t) (k t)) (Sum.inl ∘ P) (Sum.inl ∘ Q) =
        Sum.inl ∘ arcMap j P Q := funext fun w => by
      simp only [arcMap, Function.comp_apply]
      split_ifs <;> rfl
    exact e ▸ isLocalDiffeomorphAt_inl_comp_iff.2 (harc v hv)
  · rintro t ht (x | y)
    · exact congrArg Sum.inl (hin t ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩ x)
    · exact congrArg Sum.inr (hkin t ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_right _ _)⟩ y)
  · rintro u hu (a | b) hy hfar
    · have ha : a ∉ range G.seam := fun h => hy (hseam.symm.subset ⟨a, h, rfl⟩)
      refine (congrArg Sum.inl (hout u ⟨hu.1, lt_of_lt_of_le hu.2 (min_le_left _ _)⟩ a ha
        fun hm => hfar ?_)).trans (congrArg (Sum.map (j (1 - u)) (k (1 - u))) (hG (Sum.inl a))).symm
      rcases hm with ⟨z, hz, e⟩ | ⟨z, hz, e⟩
      exacts [Or.inl ⟨z, hz, (congrArg Sum.inl e).trans (hG (Sum.inl a)).symm⟩,
        Or.inr ⟨z, hz, (congrArg Sum.inl e).trans (hG (Sum.inl a)).symm⟩]
    · exact (congrArg Sum.inr (hkout u ⟨hu.1, lt_of_lt_of_le hu.2 (min_le_right _ _)⟩ b).symm).trans
        (congrArg (Sum.map (j (1 - u)) (k (1 - u))) (hG (Sum.inr b))).symm
  · rintro (a | b) hy z hz hz0
    · have ha : a ∉ range G.seam := fun h => hy (hseam.symm.subset ⟨a, h, rfl⟩)
      exact ⟨fun e => congrArg Sum.inl ((hopen a ha z hz hz0).1
          (Sum.inl_injective ((hG (Sum.inl a)).symm.trans e))),
        fun e => congrArg Sum.inl ((hopen a ha z hz hz0).2
          (Sum.inl_injective ((hG (Sum.inl a)).symm.trans e)))⟩
    · exact ⟨fun e => absurd ((hG (Sum.inr b)).symm.trans e) Sum.inr_ne_inl,
        fun e => absurd ((hG (Sum.inr b)).symm.trans e) Sum.inr_ne_inl⟩

variable [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C] {δ : SurfaceDecoration S}
  {δT : SurfaceDecoration T} {δU : SurfaceDecoration (S.union T)} {col : S.points → C}
  {colT : T.points → C} {colU : (S.union T).points → C}

omit G' in
/-- **The figure of a handle beside a cylinder** is the figure of the handle and the vertical
ribbons of the cylinder. -/
theorem handleFigure_sumInl (hj : IsHandleMap G W P Q j) (hk : IsCylinderCoordinates N k)
    (hl : ∀ x, colU (S.sumInl T x) = col x) (hr : ∀ y, colU (S.sumInr T y) = colT y) {V V' : C}
    (φ : V ⟶ V'ᘁ) :
    handleFigure (Z := (W.sum N).carrier) (δU.decorate colU {S.sumInl T p, S.sumInl T q}ᶜ)
        (fun t => Sum.map (j t) (k t)) (Sum.inl ∘ P) (Sum.inl ∘ Q) φ =
      (((handleFigure (δ.decorate col {p, q}ᶜ) j P Q φ).map
            (Sum.inl : W.carrier → (W.sum N).carrier)).1 ∪
          ((verticalFigure (δT.decorate colT univ) k).map
            (Sum.inr : N.carrier → (W.sum N).carrier)).1,
        ((handleFigure (δ.decorate col {p, q}ᶜ) j P Q φ).map
            (Sum.inl : W.carrier → (W.sum N).carrier)).2 ∪
          ((verticalFigure (δT.decorate colT univ) k).map
            (Sum.inr : N.carrier → (W.sum N).carrier)).2) := by
  obtain ⟨-, -, -, -, hreg, harcj, -, -, -⟩ := hj
  have hinj : ∀ x y, S.sumInl T x = S.sumInl T y ↔ x = y := fun x y =>
    ⟨fun e => Subtype.ext (Sum.inl_injective (congrArg Subtype.val e)), congrArg _⟩
  have hrays : SameRays ((δ.decorate col {p, q}ᶜ).sum (δT.decorate colT univ)).marks
      (δU.decorate colU {S.sumInl T p, S.sumInl T q}ᶜ).marks :=
    sameRays_sum_decorate δ δT δU (fun x _ => hl x) (fun y _ => hr y)
      (fun x => by simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, hinj])
      (fun y => iff_of_true (by
        rintro (e | e)
        all_goals exact Sum.inr_ne_inl (congrArg Subtype.val e)) trivial)
  have hv : (verticalFigure (δU.decorate colU {S.sumInl T p, S.sumInl T q}ᶜ)
        (fun t => Sum.map (j t) (k t)) : BordismFigure C (W.sum N).carrier).1 =
      ((verticalFigure (δ.decorate col {p, q}ᶜ) j).map
          (Sum.inl : W.carrier → (W.sum N).carrier)).1 ∪
        ((verticalFigure (δT.decorate colT univ) k).map
          (Sum.inr : N.carrier → (W.sum N).carrier)).1 := by
    refine Eq.trans ?_ (congrArg₂ (· ∪ ·)
      (congrArg Prod.fst (verticalFigure_map (δ.decorate col {p, q}ᶜ) j
        (Sum.inl : W.carrier → (W.sum N).carrier)
        (fun _ _ _ _ => ContMDiff.inl.mdifferentiableAt one_ne_zero)
        (fun t ht x => (hreg t ht x).mdifferentiableAt (by simp))
        (fun t ht x => (isLocalDiffeomorphAt_inl_comp_iff.2 (hreg t ht x)).mdifferentiableAt
          (by simp)))).symm
      (congrArg Prod.fst (verticalFigure_map (δT.decorate colT univ) k
        (Sum.inr : N.carrier → (W.sum N).carrier)
        (fun _ _ _ _ => ContMDiff.inr.mdifferentiableAt one_ne_zero)
        (fun t ht x => (hk.regular t ht x).mdifferentiableAt (by simp))
        (fun t ht x => (isLocalDiffeomorphAt_inr_comp_iff.2 (hk.regular t ht x)).mdifferentiableAt
          (by simp)))).symm)
    exact (congrArg Prod.fst (verticalFigure_withMarks
      (T := δU.decorate colU {S.sumInl T p, S.sumInl T q}ᶜ)
      ((δ.decorate col {p, q}ᶜ).sum (δT.decorate colT univ)).finite_marks
      ((δ.decorate col {p, q}ᶜ).sum (δT.decorate colT univ)).injOn_pt hrays.symm _)).symm.trans
        (verticalFigure_sum (δ.decorate col {p, q}ᶜ) (δT.decorate colT univ)
          (X := (W.sum N).carrier) (fun t => Sum.map (j t) (k t)))
  have harc : arcMap (fun t => Sum.map (j t) (k t)) (Sum.inl ∘ P) (Sum.inl ∘ Q) =
      (Sum.inl ∘ arcMap j P Q : ℝ × ℂ → (W.sum N).carrier) := funext fun w => by
    show _ = Sum.inl (arcMap j P Q w)
    simp only [arcMap, Function.comp_apply]
    split_ifs <;> rfl
  exact handleFigure_eq_map_union (D := δ.decorate col {p, q}ᶜ)
    (ι := (Sum.inl : W.carrier → (W.sum N).carrier)) (ContMDiff.inl.mdifferentiable one_ne_zero)
    (fun t ht => (harcj (t, 0) ⟨ht, Metric.mem_ball_self one_pos⟩).mdifferentiableAt (by simp))
    harc _ (image_empty _) hv φ

end Left

section Right

variable {S S' T : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {c' : Module.RaySpace (TangentSpace (𝓡 2) (T.sumInr S p : (T.union S).surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (T.sumInr S q : (T.union S).surface.carrier))}
  {G : S.Glueing p q c S'}
  (G' : (T.union S).Glueing (T.sumInr S p) (T.sumInr S q) c' (T.union S'))
  {W : BordismB S.surface S'.surface}
  {N : BordismB T.surface T.surface}
  {P Q : ℂ → S.surface.carrier}
  {j : ℝ → S.surface.carrier → W.carrier} {k : ℝ → T.surface.carrier → N.carrier}

/-- **A handle beside a cylinder is a handle of the disjoint union.** -/
theorem IsHandleMap.sumInr (hG : ∀ y, G'.collapse y = Sum.map id G.collapse y)
    (hj : IsHandleMap G W P Q j) (hk : IsCylinderCoordinates N k) :
    IsHandleMap G' (N.sum W) (Sum.inr ∘ P) (Sum.inr ∘ Q) fun t => Sum.map (k t) (j t) := by
  obtain ⟨hD, hjc, hjs, hiff, hreg, harc, ⟨ε, hε, hin⟩, ⟨ε', hε', hout⟩, hopen⟩ := hj
  obtain ⟨η, hη, hkin⟩ := hk.eq_inCollar
  obtain ⟨η', hη', hkout⟩ := hk.eq_outCollar
  have hseam := range_seam_of_sumInr G G' hG
  refine ⟨hD.sumInr G G' hG, ?_, ?_, ?_, ?_, fun v hv => ?_, ⟨min ε η, lt_min hε hη, ?_⟩,
    ⟨min ε' η', lt_min hε' hη', ?_⟩, ?_⟩
  · -- continuity
    set π : ℝ → ℝ := fun t => (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) with hπ'
    have hπ : ∀ {A : Type} [TopologicalSpace A],
        Continuous fun v : ℝ × A => (π v.1, v.2) := fun {A} _ =>
      (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd
    have hj' : Continuous fun v : ℝ × S.surface.carrier => Function.uncurry j (π v.1, v.2) :=
      hjc.comp_continuous hπ fun v => ⟨(projIcc 0 1 zero_le_one v.1).2, trivial⟩
    refine ((hk.continuous.sumMap hj').comp
      (Diffeomorph.prodSumDistrib (𝓡 2) 𝓘(ℝ, ℝ) T.surface.carrier S.surface.carrier ℝ
        ∞).continuous).continuousOn.congr fun v hv => ?_
    obtain ⟨t, y | x⟩ := v
    swap
    · show Sum.inr (j t x) = Sum.inr (j (π t) x)
      rw [show π t = t from congrArg Subtype.val (projIcc_of_mem zero_le_one hv.1)]
    · rfl
  · rintro (w | w) -
    swap
    · obtain ⟨⟨t, x⟩, ht, e⟩ := hjs (mem_univ w)
      exact ⟨(t, Sum.inr x), ⟨ht.1, trivial⟩, congrArg Sum.inr e⟩
    · obtain ⟨⟨t, y⟩, ht, e⟩ := hk.surjOn (mem_univ w)
      exact ⟨(t, Sum.inl y), ⟨ht.1, trivial⟩, congrArg Sum.inl e⟩
  · rintro t ht t' ht' (y | x) (y' | x')
    pick_goal 4
    · refine (Sum.inr_injective.eq_iff.trans (hiff t ht t' ht' x x')).trans ⟨?_, ?_⟩
      · rintro (⟨e₁, e₂⟩ | ⟨e₁, e₂, z, hz, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩)
        exacts [Or.inl ⟨e₁, congrArg Sum.inr e₂⟩,
          Or.inr ⟨e₁, e₂, z, hz, Or.inl ⟨congrArg Sum.inr h₁, congrArg Sum.inr h₂⟩⟩,
          Or.inr ⟨e₁, e₂, z, hz, Or.inr ⟨congrArg Sum.inr h₁, congrArg Sum.inr h₂⟩⟩]
      · rintro (⟨e₁, e₂⟩ | ⟨e₁, e₂, z, hz, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩)
        exacts [Or.inl ⟨e₁, Sum.inr_injective e₂⟩,
          Or.inr ⟨e₁, e₂, z, hz, Or.inl ⟨Sum.inr_injective h₁, Sum.inr_injective h₂⟩⟩,
          Or.inr ⟨e₁, e₂, z, hz, Or.inr ⟨Sum.inr_injective h₁, Sum.inr_injective h₂⟩⟩]
    pick_goal 3
    · refine iff_of_false Sum.inr_ne_inl ?_
      rintro (⟨-, e⟩ | ⟨-, -, z, -, ⟨-, e⟩ | ⟨e, -⟩⟩)
      exacts [Sum.inr_ne_inl e, Sum.inl_ne_inr e, Sum.inl_ne_inr e]
    pick_goal 2
    · refine iff_of_false Sum.inl_ne_inr ?_
      rintro (⟨-, e⟩ | ⟨-, -, z, -, ⟨e, -⟩ | ⟨-, e⟩⟩)
      exacts [Sum.inl_ne_inr e, Sum.inl_ne_inr e, Sum.inl_ne_inr e]
    · refine Sum.inl_injective.eq_iff.trans ⟨fun e => ?_, ?_⟩
      · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1
          (hk.injOn (x₁ := (t, y)) ⟨ht, trivial⟩ (x₂ := (t', y')) ⟨ht', trivial⟩ e)
        exact Or.inl ⟨e₁, congrArg Sum.inl e₂⟩
      · rintro (⟨rfl, e⟩ | ⟨-, -, z, -, ⟨e, -⟩ | ⟨-, e⟩⟩)
        · rw [Sum.inl_injective e]
        all_goals exact absurd e Sum.inl_ne_inr
  · rintro t ht v
    have hF : Function.uncurry (fun t => Sum.map (k t) (j t)) =
        Sum.map (Function.uncurry k) (Function.uncurry j) ∘
          (Diffeomorph.prodSumDistrib (𝓡 2) 𝓘(ℝ, ℝ) T.surface.carrier S.surface.carrier ℝ ∞) :=
      funext (by rintro ⟨t, x | y⟩ <;> rfl)
    refine hF ▸ IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) (N.sum W).carrier
      (Diffeomorph.isLocalDiffeomorph _ (t, v)) ?_
    rcases v with y | x
    swap
    exacts [isLocalDiffeomorphAt_sumMap_inr_iff.2 (hreg t ht x),
      isLocalDiffeomorphAt_sumMap_inl_iff.2 (hk.regular t ht y)]
  · have e : arcMap (fun t => Sum.map (k t) (j t)) (Sum.inr ∘ P) (Sum.inr ∘ Q) =
        Sum.inr ∘ arcMap j P Q := funext fun w => by
      simp only [arcMap, Function.comp_apply]
      split_ifs <;> rfl
    exact e ▸ isLocalDiffeomorphAt_inr_comp_iff.2 (harc v hv)
  · rintro t ht (y | x)
    swap
    · exact congrArg Sum.inr (hin t ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩ x)
    · exact congrArg Sum.inl (hkin t ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_right _ _)⟩ y)
  · rintro u hu (b | a) hy hfar
    swap
    · have ha : a ∉ range G.seam := fun h => hy (hseam.symm.subset ⟨a, h, rfl⟩)
      refine (congrArg Sum.inr (hout u ⟨hu.1, lt_of_lt_of_le hu.2 (min_le_left _ _)⟩ a ha
        fun hm => hfar ?_)).trans (congrArg (Sum.map (k (1 - u)) (j (1 - u))) (hG (Sum.inr a))).symm
      rcases hm with ⟨z, hz, e⟩ | ⟨z, hz, e⟩
      exacts [Or.inl ⟨z, hz, (congrArg Sum.inr e).trans (hG (Sum.inr a)).symm⟩,
        Or.inr ⟨z, hz, (congrArg Sum.inr e).trans (hG (Sum.inr a)).symm⟩]
    · exact (congrArg Sum.inl (hkout u ⟨hu.1, lt_of_lt_of_le hu.2 (min_le_right _ _)⟩ b).symm).trans
        (congrArg (Sum.map (k (1 - u)) (j (1 - u))) (hG (Sum.inl b))).symm
  · rintro (b | a) hy z hz hz0
    swap
    · have ha : a ∉ range G.seam := fun h => hy (hseam.symm.subset ⟨a, h, rfl⟩)
      exact ⟨fun e => congrArg Sum.inr ((hopen a ha z hz hz0).1
          (Sum.inr_injective ((hG (Sum.inr a)).symm.trans e))),
        fun e => congrArg Sum.inr ((hopen a ha z hz hz0).2
          (Sum.inr_injective ((hG (Sum.inr a)).symm.trans e)))⟩
    · exact ⟨fun e => absurd ((hG (Sum.inl b)).symm.trans e) Sum.inl_ne_inr,
        fun e => absurd ((hG (Sum.inl b)).symm.trans e) Sum.inl_ne_inr⟩

variable [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C] {δ : SurfaceDecoration S}
  {δT : SurfaceDecoration T} {δU : SurfaceDecoration (T.union S)} {col : S.points → C}
  {colT : T.points → C} {colU : (T.union S).points → C}

omit G' in
/-- **The figure of a handle beside a cylinder** is the figure of the handle and the vertical
ribbons of the cylinder. -/
theorem handleFigure_sumInr (hj : IsHandleMap G W P Q j) (hk : IsCylinderCoordinates N k)
    (hl : ∀ x, colU (T.sumInr S x) = col x) (hr : ∀ y, colU (T.sumInl S y) = colT y) {V V' : C}
    (φ : V ⟶ V'ᘁ) :
    handleFigure (Z := (N.sum W).carrier) (δU.decorate colU {T.sumInr S p, T.sumInr S q}ᶜ)
        (fun t => Sum.map (k t) (j t)) (Sum.inr ∘ P) (Sum.inr ∘ Q) φ =
      (((handleFigure (δ.decorate col {p, q}ᶜ) j P Q φ).map
            (Sum.inr : W.carrier → (N.sum W).carrier)).1 ∪
          ((verticalFigure (δT.decorate colT univ) k).map
            (Sum.inl : N.carrier → (N.sum W).carrier)).1,
        ((handleFigure (δ.decorate col {p, q}ᶜ) j P Q φ).map
            (Sum.inr : W.carrier → (N.sum W).carrier)).2 ∪
          ((verticalFigure (δT.decorate colT univ) k).map
            (Sum.inl : N.carrier → (N.sum W).carrier)).2) := by
  obtain ⟨-, -, -, -, hreg, harcj, -, -, -⟩ := hj
  have hinj : ∀ x y, T.sumInr S x = T.sumInr S y ↔ x = y := fun x y =>
    ⟨fun e => Subtype.ext (Sum.inr_injective (congrArg Subtype.val e)), congrArg _⟩
  have hrays : SameRays ((δT.decorate colT univ).sum (δ.decorate col {p, q}ᶜ)).marks
      (δU.decorate colU {T.sumInr S p, T.sumInr S q}ᶜ).marks :=
    sameRays_sum_decorate δT δ δU (fun y _ => hr y) (fun x _ => hl x)
      (fun y => iff_of_true (by
        rintro (e | e)
        all_goals exact Sum.inl_ne_inr (congrArg Subtype.val e)) trivial)
      (fun x => by simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, hinj])
  have hv : (verticalFigure (δU.decorate colU {T.sumInr S p, T.sumInr S q}ᶜ)
        (fun t => Sum.map (k t) (j t)) : BordismFigure C (N.sum W).carrier).1 =
      ((verticalFigure (δ.decorate col {p, q}ᶜ) j).map
          (Sum.inr : W.carrier → (N.sum W).carrier)).1 ∪
        ((verticalFigure (δT.decorate colT univ) k).map
          (Sum.inl : N.carrier → (N.sum W).carrier)).1 := by
    refine Eq.trans ?_ (congrArg₂ (· ∪ ·)
      (congrArg Prod.fst (verticalFigure_map (δ.decorate col {p, q}ᶜ) j
        (Sum.inr : W.carrier → (N.sum W).carrier)
        (fun _ _ _ _ => ContMDiff.inr.mdifferentiableAt one_ne_zero)
        (fun t ht x => (hreg t ht x).mdifferentiableAt (by simp))
        (fun t ht x => (isLocalDiffeomorphAt_inr_comp_iff.2 (hreg t ht x)).mdifferentiableAt
          (by simp)))).symm
      (congrArg Prod.fst (verticalFigure_map (δT.decorate colT univ) k
        (Sum.inl : N.carrier → (N.sum W).carrier)
        (fun _ _ _ _ => ContMDiff.inl.mdifferentiableAt one_ne_zero)
        (fun t ht x => (hk.regular t ht x).mdifferentiableAt (by simp))
        (fun t ht x => (isLocalDiffeomorphAt_inl_comp_iff.2 (hk.regular t ht x)).mdifferentiableAt
          (by simp)))).symm)
    exact (congrArg Prod.fst (verticalFigure_withMarks
      (T := δU.decorate colU {T.sumInr S p, T.sumInr S q}ᶜ)
      ((δT.decorate colT univ).sum (δ.decorate col {p, q}ᶜ)).finite_marks
      ((δT.decorate colT univ).sum (δ.decorate col {p, q}ᶜ)).injOn_pt hrays.symm _)).symm.trans
        ((verticalFigure_sum (δT.decorate colT univ) (δ.decorate col {p, q}ᶜ)
          (X := (N.sum W).carrier) (fun t => Sum.map (k t) (j t))).trans (union_comm _ _))
  have harc : arcMap (fun t => Sum.map (k t) (j t)) (Sum.inr ∘ P) (Sum.inr ∘ Q) =
      (Sum.inr ∘ arcMap j P Q : ℝ × ℂ → (N.sum W).carrier) := funext fun w => by
    show _ = Sum.inr (arcMap j P Q w)
    simp only [arcMap, Function.comp_apply]
    split_ifs <;> rfl
  exact handleFigure_eq_map_union (D := δ.decorate col {p, q}ᶜ)
    (ι := (Sum.inr : W.carrier → (N.sum W).carrier)) (ContMDiff.inr.mdifferentiable one_ne_zero)
    (fun t ht => (harcj (t, 0) ⟨ht, Metric.mem_ball_self one_pos⟩).mdifferentiableAt (by simp))
    harc _ (image_empty _) hv φ

end Right

end FarTopology.ConformalBlocks

end
