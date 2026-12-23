/-
Tests for sums of triples along spheres.
-/
import Canon.CGP.CompatibleTriple
import Canon.Lemmas.Checks.RibbonGraph.Meridian.FreelyHomotopic
import Canon.Lemmas.EulerStructure.Locus.NullLoop
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold3.ConnectedSum.MapsInto
import Canon.Lemmas.Published5.SphereSum.Axis
import Canon.Lemmas.Published5.SphereSum.DisjointUnion
import Canon.Lemmas.Published5.SphereSum.Meridians
import Canon.Lemmas.Published5.SphereSum.Sphere
import Canon.Lemmas.Published5.SphereSum.SphereHandle
import Canon.Lemmas.Published5.SphereSum.TwoUnknotsFigure
import Canon.Lemmas.SingularCohomology.One
import Canon.Published5.SphereSum

/-!
# Tests for `Published5.IsSphereSum` and `Published5.IsSelfSum`

Balls that meet a figure in a straight arc:

* `isArc_axis`: a straight ribbon.
* `not_isArc_axis`, `not_isArc_turning`, `not_isArc_gap`, `not_isArc_coupon`: no arcs are a ribbon
  with the opposite direction, one that turns about its core, one with a gap, and a figure with a
  coupon.

Connected sums of two triples:

* `exists_isGluing_iff`, `isSphereSum_void_iff`: their manifolds are the connected sums of oriented
  manifolds.
* `isSphereSum_none_iff`, `isSphereSum_sphere`: sums along balls that do not meet the graphs, and
  the 3-sphere as a unit for them.
* `isSphereSum_roundGraph`, `not_isSphereSum_roundGraph`: the sum of two unknots of one colour along
  their edges is the unknot, and two unknots of different colours have no such sum.
* `isSphereSum_symm`: the two triples can be exchanged.
* `isCompatible_of_isSphereSum`: the sum of two compatible triples is compatible.

Sums of a triple with itself:

* `isSelfSum_of_isSphereSum`: a connected sum of two triples is a sum of their disjoint union with
  itself.
* `exists_isSelfSum_twoUnknots`, `exists_isSelfSum_sphere`: two unknots give one, and the 3-sphere
  gives the product of the 2-sphere and the circle.
* `isCompatible_of_isSelfSum`, `not_isSelfSum_void`: a sum of a compatible triple with itself is
  compatible, and the empty graph has no such sum along edges.
-/

namespace Published5.SphereSumTest

open CategoryTheory MonoidalCategory Set Metric Module RibbonGraphB AlgebraicTopology IsSphereSum
  UnknotBalls
open scoped Manifold ContDiff

universe v u

/-! ### Balls that meet a figure in a straight arc -/

section Arc

variable {C : Type*} [Category C]

omit [Category C] in
/-- The identity of space moves nothing. -/
theorem move_id {S : Set (Σ x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x ×
    TangentSpace (𝓡 3) x × C)} : move (𝓡 3) (𝓡 3) id S = S := by
  simp only [move, mfderiv_id]
  exact image_id _

/-- In the identical chart of space an arc is a figure that consists of the line alone. -/
theorem isArc_id_iff {F : Set (Σ x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x ×
      TangentSpace (𝓡 3) x × C) × Set ((unitSquare → EuclideanSpace ℝ (Fin 3)) × Arrow C)}
    {X : Option C} {p v : EuclideanSpace ℝ (Fin 3)} :
    IsArc (I := 𝓡 3) id F X p v ↔ F = (line X p v, ∅) := by
  rw [IsArc, move_id, range_id, Prod.ext_iff, eq_empty_iff_forall_notMem]
  simp only [mem_univ, and_true, ofPred_mem_eq, disjoint_univ, range_eq_empty_iff]
  refine and_congr_right fun _ => forall₂_congr fun w _ => ?_
  exact iff_of_false (fun h => h.false ⟨0, ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩) id

/-- Example. A straight ribbon with a constant framing is an arc. -/
theorem isArc_axis (X : C) : IsArc (I := 𝓡 3) id
    (axis X univ fun _ => EuclideanSpace.single 1 1, ∅) (some X)
    (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) := by
  have h := line_single X (one_mul 1)
  rw [one_smul] at h
  rw [isArc_id_iff, h]
  simp [axis]

/-- Non-example. In the opposite direction it is not. -/
theorem not_isArc_axis (X : C) : ¬ IsArc (I := 𝓡 3) id
    (axis X univ fun _ => EuclideanSpace.single 1 1, ∅) (some X)
    (-EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) := by
  rw [isArc_id_iff]
  intro h
  obtain ⟨t, -, a, ha, b, hb, c, h⟩ := (congrArg Prod.fst h).superset
    ⟨X, rfl, 0, 1, one_pos, 1, one_pos, 0, rfl⟩
  have h1 : (1 : ℝ) • -EuclideanSpace.single 0 1 =
      (a • EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) :=
    congrArg (fun z => (z.2.1 : EuclideanSpace ℝ (Fin 3))) h
  have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h1
  simp at h2
  linarith

/-- Non-example. A straight ribbon that turns about its core is not an arc: at two of its points the
framings differ by the angle `g t - g s`. -/
theorem not_isArc_turning (X : C) {g : ℝ → ℝ} {s t : ℝ} (hg : Real.sin (g t - g s) ≠ 0)
    (Y : Option C) (p v : EuclideanSpace ℝ (Fin 3)) :
    ¬ IsArc (I := 𝓡 3) id (axis X univ fun t => Real.cos (g t) • EuclideanSpace.single 1 1 +
      Real.sin (g t) • EuclideanSpace.single 2 1, ∅) Y p v := by
  rw [isArc_id_iff]
  intro h
  have key : ∀ t, ∃ b : ℝ, b * v 1 = Real.cos (g t) ∧ b * v 2 = Real.sin (g t) := by
    intro t
    obtain ⟨_, -, _, a, ha, b, -, c, h⟩ := (congrArg Prod.fst h).subset
      ⟨t, mem_univ _, 1, one_pos, 1, one_pos, 0, rfl⟩
    have h1 : (1 : ℝ) • EuclideanSpace.single 0 1 = a • p :=
      congrArg (fun z => (z.2.1 : EuclideanSpace ℝ (Fin 3))) h
    have h2 : (1 : ℝ) • (Real.cos (g t) • EuclideanSpace.single 1 1 +
        Real.sin (g t) • EuclideanSpace.single 2 1) + (0 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) =
        b • v + c • p := congrArg (fun z => (z.2.2.1 : EuclideanSpace ℝ (Fin 3))) h
    have hp : ∀ k : Fin 3, k ≠ 0 → p k = 0 := fun k hk => by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x k) h1
      simpa [hk, ha.ne'] using this.symm
    refine ⟨b, ?_, ?_⟩
    · have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h2
      simpa [hp] using this.symm
    · have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h2
      simpa [hp] using this.symm
  obtain ⟨b, h1, h2⟩ := key t
  obtain ⟨b', h1', h2'⟩ := key s
  refine hg ?_
  rw [Real.sin_sub, ← h1, ← h2, ← h1', ← h2']
  ring

/-- Non-example. A straight ribbon with a gap is not an arc. -/
theorem not_isArc_gap (X : C) (Y : Option C) (p v : EuclideanSpace ℝ (Fin 3)) :
    ¬ IsArc (I := 𝓡 3) id
      (axis X {t | 1 / 2 ≤ |t|} fun _ => EuclideanSpace.single 1 1, ∅) Y p v := by
  rw [isArc_id_iff]
  intro h
  obtain ⟨Z, hZ, -⟩ := (congrArg Prod.fst h).subset
    ⟨1, by norm_num, 1, one_pos, 1, one_pos, 0, rfl⟩
  obtain ⟨t, ht, a, ha, b, hb, c, h⟩ := (congrArg Prod.fst h).superset
    ⟨Z, hZ, 0, 1, one_pos, 1, one_pos, 0, rfl⟩
  have h1 : (0 : ℝ) • p = EuclideanSpace.single 0 t := congrArg Sigma.fst h
  have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h1
  simp at h2
  norm_num [← h2] at ht

/-- Non-example. A figure with a coupon in the ball is not an arc. -/
theorem not_isArc_coupon (S : Set (Σ x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x ×
      TangentSpace (𝓡 3) x × C)) (w : (unitSquare → EuclideanSpace ℝ (Fin 3)) × Arrow C)
    (Y : Option C) (p v : EuclideanSpace ℝ (Fin 3)) : ¬ IsArc (I := 𝓡 3) id (S, {w}) Y p v := by
  rw [isArc_id_iff]
  exact fun h => singleton_ne_empty w (congrArg Prod.snd h)

end Arc

/-! ### Classes that agree -/

section Classes

variable {G : Type*} [AddCommGroup G] {M : Type u} [TopologicalSpace M]

/-- Link. Two classes of one complement agree everywhere exactly when they are equal. -/
theorem agreeOutside_empty_iff {P : Set M} {w w' : singularCohomologyB ℤ ↥Pᶜ G 1} :
    AgreeOutside ∅ id w w' ↔ w = w' := by
  constructor
  · rintro ⟨ι, κ, hι, hκ, h⟩
    let e : C(↥Pᶜ, ↥(P ∪ ∅)ᶜ) := ⟨fun x => ⟨x, fun h => h.elim x.2 id⟩, by fun_prop⟩
    have e₁ : ι.comp e = ContinuousMap.id _ := ContinuousMap.ext fun x => Subtype.ext (hι _)
    have e₂ : κ.comp e = ContinuousMap.id _ := ContinuousMap.ext fun x => Subtype.ext (hκ _)
    have := congrArg (singularCohomologyB.map ℤ G 1 e) h
    rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
      ← singularCohomologyB.map_comp, e₁, e₂, singularCohomologyB.map_id] at this
  · rintro rfl
    exact ⟨⟨fun x => ⟨x, fun h => x.2 (Or.inl h)⟩, by fun_prop⟩,
      ⟨fun x => ⟨x, fun h => x.2 (Or.inl h)⟩, by fun_prop⟩, fun _ => rfl, fun _ => rfl, rfl⟩

end Classes

/-! ### Symmetry -/

section Symmetry

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {G : Type*} [AddCommGroup G]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {M₁ : Type u} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [IsManifold I₁ ∞ M₁] {o₁ : Manifold.Orientation I₁ M₁}
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {M₂ : Type u} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  [IsManifold I₂ ∞ M₂] {o₂ : Manifold.Orientation I₂ M₂}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- Property. The sum is symmetric in the two triples. -/
theorem isSphereSum_symm {X : Option C}
    {T₁ : InManifold C o₁} {w₁ : singularCohomologyB ℤ ↥(T₁.support)ᶜ G 1}
    {T₂ : InManifold C o₂} {w₂ : singularCohomologyB ℤ ↥(T₂.support)ᶜ G 1}
    {T : InManifold C o} {w : singularCohomologyB ℤ ↥(T.support)ᶜ G 1}
    (h : IsSphereSum X T₁ w₁ T₂ w₂ T w) : IsSphereSum X T₂ w₂ T₁ w₁ T w := by
  obtain ⟨i₁, i₂, j₁, j₂, p, v, hg, c₁, c₂, hT, a₁, a₂⟩ := h
  obtain ⟨L, hL⟩ := exists_reverses
  refine ⟨i₂ ∘ L, i₁ ∘ L, j₂, j₁, L.symm (-p), L.symm v, isGluing_symm hg hL,
    .comp_isometry hg.2.1.1 L (by simpa using c₂), .comp_isometry hg.1.1 L (by simpa using c₁), ?_⟩
  rw [comp_image_ball, comp_image_ball]
  exact ⟨hT.trans (sup_comm _ _), a₂, a₁⟩

end Symmetry

/-! ### The connected sum of oriented manifolds -/

section Underlying

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {G : Type*} [AddCommGroup G]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M₁ : Type u} [TopologicalSpace M₁] [ChartedSpace H M₁] [IsManifold I ∞ M₁]
  {o₁ : Manifold.Orientation I M₁}
  {M₂ : Type u} [TopologicalSpace M₂] [ChartedSpace H M₂] [IsManifold I ∞ M₂]
  {o₂ : Manifold.Orientation I M₂}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M}

/-- Link. Two manifolds are glued along the spheres of two balls exactly when the result is their
connected sum. -/
theorem exists_isGluing_iff :
    (∃ i₁ i₂ j₁ j₂, IsGluing o₁ o₂ o i₁ i₂ j₁ j₂) ↔ Manifold3.IsConnectedSum o₁ o₂ o := by
  obtain ⟨oS, hS⟩ :
      ∃ oS, Manifold.Orientation.ofModel (𝓡 3) oS = Manifold.Orientation.euclidean 3 :=
    ⟨_, rfl⟩
  constructor
  · rintro ⟨i₁, i₂, j₁, j₂, ⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, h⟩
    refine Manifold3.isConnectedSum_iff_mapsInto.2
      ⟨i₁, i₂, j₁, j₂, h1, h2, h4, h5, ⟨-oS, fun x => ?_, fun x => ?_⟩, h⟩
    · rw [← Manifold.Orientation.neg_ofModel, hS]
      exact Manifold.Orientation.neg_neg o₁ ▸ (h3 x).neg
    · rw [← Manifold.Orientation.neg_ofModel, hS]
      exact (h6 x).neg
  · intro h
    obtain ⟨i₁, i₂, j₁, j₂, h1, h2, h3, h4, ⟨oE, hp, hr⟩, h⟩ :=
      Manifold3.isConnectedSum_iff_mapsInto.1 h
    rcases _root_.Orientation.eq_or_eq_neg oE oS (Fintype.card_fin _) with rfl | rfl
    · obtain ⟨L, hL⟩ := exists_reverses
      rw [hS] at hp hr
      have e1 : (i₁ ∘ L) 0 = i₁ 0 := by simp
      have e2 : (i₂ ∘ L) 0 = i₂ 0 := by simp
      refine ⟨i₁ ∘ L, i₂ ∘ L, j₁, j₂, isBall_neg_comp ⟨h1, h2, hp⟩ hL, ?_, ?_⟩
      · have := isBall_neg_comp (o := -o₂) ⟨h3, h4, hr⟩ hL
        rwa [Manifold.Orientation.neg_neg] at this
      obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := h
      rw [e1, e2]
      refine ⟨g1, g2, g3, g4, g5, g6, g7, ?_, fun x hx => ?_⟩
      · rw [g8, image_comp, image_compl_eq L.bijective, image_singleton, map_zero]
      · show j₁ (i₁ (L x)) = j₂ (i₂ (L _))
        rw [g9 _ (by simpa using hx), inversion_map]
    · rw [← Manifold.Orientation.neg_ofModel, hS] at hp hr
      refine ⟨i₁, i₂, j₁, j₂, ⟨h1, h2, fun x => ?_⟩, ⟨h3, h4, fun x => ?_⟩, h⟩
      · have := (hp x).neg
        rwa [Manifold.Orientation.neg_neg] at this
      · have := (hr x).neg
        rwa [Manifold.Orientation.neg_neg, Manifold.Orientation.neg_neg] at this

/-- Link. The manifold of a sum of triples along a sphere is a connected sum of their manifolds. -/
theorem isConnectedSum_of_isSphereSum {X : Option C}
    {T₁ : InManifold C o₁} {w₁ : singularCohomologyB ℤ ↥(T₁.support)ᶜ G 1}
    {T₂ : InManifold C o₂} {w₂ : singularCohomologyB ℤ ↥(T₂.support)ᶜ G 1}
    {T : InManifold C o} {w : singularCohomologyB ℤ ↥(T.support)ᶜ G 1}
    (h : IsSphereSum X T₁ w₁ T₂ w₂ T w) : Manifold3.IsConnectedSum o₁ o₂ o := by
  obtain ⟨i₁, i₂, j₁, j₂, -, -, h, -⟩ := h
  exact exists_isGluing_iff.1 ⟨i₁, i₂, j₁, j₂, h⟩

/-- Link. For empty graphs and zero classes, the sums are the connected sums of oriented
manifolds. -/
theorem isSphereSum_void_iff :
    IsSphereSum none (InManifold.void o₁ : InManifold C o₁) (0 : singularCohomologyB ℤ _ G 1)
      (InManifold.void o₂ : InManifold C o₂) (0 : singularCohomologyB ℤ _ G 1)
      (InManifold.void o : InManifold C o) (0 : singularCohomologyB ℤ _ G 1) ↔
      Manifold3.IsConnectedSum o₁ o₂ o := by
  refine ⟨isConnectedSum_of_isSphereSum, fun h => ?_⟩
  obtain ⟨i₁, i₂, j₁, j₂, h⟩ := exists_isGluing_iff.2 h
  refine ⟨i₁, i₂, j₁, j₂, 0, 0, h, isArc_none_iff.2 ?_, isArc_none_iff.2 ?_, ?_, ?_, ?_⟩
  · simp [points, InManifold.figure, InManifold.void]
  · simp [points, InManifold.figure, InManifold.void]
  · simp [outside, move, InManifold.figure, InManifold.void]
  · refine agreeOutside_of_continuousOn (h.2.2.1.contMDiffOn.continuousOn.mono ?_) ?_ ?_
    · exact fun x hx h0 => hx (Or.inr ⟨0, mem_ball_self one_pos, h0.symm⟩)
    · exact fun x _ hx => (InManifold.void_support o).subset hx
    · simp
  · refine agreeOutside_of_continuousOn (h.2.2.2.2.1.contMDiffOn.continuousOn.mono ?_) ?_ ?_
    · exact fun x hx h0 => hx (Or.inr ⟨0, mem_ball_self one_pos, h0.symm⟩)
    · exact fun x _ hx => (InManifold.void_support o).subset hx
    · simp

end Underlying

/-! ### Sums along balls that do not meet the graphs -/

section None

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {G : Type*} [AddCommGroup G]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {M₁ : Type u} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [IsManifold I₁ ∞ M₁] {o₁ : Manifold.Orientation I₁ M₁}
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {M₂ : Type u} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  [IsManifold I₂ ∞ M₂] {o₂ : Manifold.Orientation I₂ M₂}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- Link. Without a colour, the sums are the connected sums of CGP (12): the balls do not meet the
graphs, the graph of the sum is the union of the two whole graphs, and its class restricts to the
two classes outside the balls. -/
theorem isSphereSum_none_iff
    {T₁ : InManifold C o₁} {w₁ : singularCohomologyB ℤ ↥(T₁.support)ᶜ G 1}
    {T₂ : InManifold C o₂} {w₂ : singularCohomologyB ℤ ↥(T₂.support)ᶜ G 1}
    {T : InManifold C o} {w : singularCohomologyB ℤ ↥(T.support)ᶜ G 1} :
    IsSphereSum none T₁ w₁ T₂ w₂ T w ↔ ∃ i₁ i₂ j₁ j₂, IsGluing o₁ o₂ o i₁ i₂ j₁ j₂ ∧
      Disjoint (range i₁) T₁.support ∧ Disjoint (range i₂) T₂.support ∧
      T.figure = outside I T₁.figure ∅ j₁ ⊔ outside I T₂.figure ∅ j₂ ∧
      AgreeOutside (i₁ '' ball 0 1) j₁ w₁ w ∧ AgreeOutside (i₂ '' ball 0 1) j₂ w₂ w := by
  simp only [IsSphereSum, isArc_none_iff, points_figure, exists_const]
  refine exists₄_congr fun i₁ i₂ j₁ j₂ => and_congr_right fun _ => and_congr_right fun h₁ =>
    and_congr_right fun h₂ => ?_
  rw [outside_of_disjoint (h₁.mono_left (image_subset_range _ _)),
    outside_of_disjoint (h₂.mono_left (image_subset_range _ _))]

end None

section Unit

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {G : Type*} [AddCommGroup G]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- Example. The unit law: a triple is the connected sum of itself and of the 3-sphere with the
empty graph, along any ball that does not meet its graph. -/
theorem isSphereSum_sphere {i : EuclideanSpace ℝ (Fin 3) → M} (hi : IsBall (-o) i)
    {T : InManifold C o} (h : Disjoint (range i) T.support)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ G 1) :
    IsSphereSum none T w (InManifold.void (Manifold.sphereOrientation 3)) 0 T w := by
  have hr : range (chart false) = {chart true 0}ᶜ := range_chart false
  have hK : ((InManifold.void (Manifold.sphereOrientation 3) : InManifold C _).support ∪
      chart true '' ball 0 1)ᶜ = chart false '' closedBall 0 1 := by
    rw [InManifold.void_support, empty_union, compl_image_ball true]
    rfl
  have key : ∀ z, (i ∘ Function.invFun (chart false)) (chart false z) = i z := fun z =>
    congrArg i (Function.leftInverse_invFun (injective_chart false) z)
  have hS : SimplyConnectedSpace ↥(((InManifold.void (Manifold.sphereOrientation 3) :
      InManifold C _).support ∪ chart true '' ball 0 1)ᶜ) := by
    rw [hK]
    have hc : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      (convex_closedBall 0 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
    have he : Topology.IsEmbedding (chart false) :=
      (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
        (isLocalDiffeomorph_chart false).contMDiff.continuous (injective_chart false)
        (isLocalDiffeomorph_chart false).isOpenMap).isEmbedding
    have := (he.homeomorphImage (closedBall 0 1)).symm.contractibleSpace
    infer_instance
  refine isSphereSum_none_iff.2 ⟨i, chart true, id, i ∘ Function.invFun (chart false),
    isGluing_sphere hi, h, ?_, ?_, ?_, ?_⟩
  · rw [InManifold.void_support]
    exact disjoint_empty _
  · rw [outside_id]
    simp [outside, move, InManifold.void, InManifold.figure]
  · exact ⟨⟨fun x => ⟨x, fun h => x.2 (Or.inl h)⟩, by fun_prop⟩,
      ⟨fun x => ⟨x, fun h => x.2 (Or.inl h)⟩, by fun_prop⟩, fun _ => rfl, fun _ => rfl, rfl⟩
  · refine agreeOutside_of_continuousOn
      ((isGluing_sphere hi).2.2.2.2.1.contMDiffOn.continuousOn.mono ?_) ?_ fun ι κ _ _ => ?_
    · exact compl_subset_compl.2 (singleton_subset_iff.2
        (Or.inr (mem_image_of_mem _ (mem_ball_self one_pos))))
    · rintro y hy
      obtain ⟨z, hz, rfl⟩ := hK.subset hy
      rw [key]
      exact disjoint_left.1 h (mem_range_self z)
    · have := subsingleton_singularCohomology_one ℤ (A := G) (X := ↥(((InManifold.void
        (Manifold.sphereOrientation 3) : InManifold C _).support ∪ chart true '' ball 0 1)ᶜ))
      exact Subsingleton.elim _ _

end Unit

/-! ### Sums along edges -/

section Unknot

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {G : Type*} [AddCommGroup G]

/-- Example. The connected sum of two unknots of one colour along their edges is the unknot of this
colour. -/
theorem isSphereSum_roundGraph (X : C) (d : Bool)
    (w : singularCohomologyB ℤ ↥((roundGraph X d).support)ᶜ G 1) :
    IsSphereSum (some X) (roundGraph X d) w (roundGraph X d) w (roundGraph X d) w := by
  have hcl : ∀ K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      AgreeOutside K id w w := fun K =>
    ⟨⟨fun x => ⟨x, fun h => x.2 (Or.inl h)⟩, by fun_prop⟩,
      ⟨fun x => ⟨x, fun h => x.2 (Or.inl h)⟩, by fun_prop⟩, fun _ => rfl, fun _ => rfl, rfl⟩
  refine ⟨chart false, chart true, id, id, _, _, isGluing_chart, isArc_chart X d false, ?_, ?_,
    hcl _, hcl _⟩
  · rw [← neg_smul]
    convert isArc_chart X d true using 2
    cases d <;> simp [sign]
  · rw [outside_id, outside_id]
    refine Prod.ext ?_ ?_
    · ext z
      exact ⟨fun hz => (not_and_or.1 fun h => disjoint_left.1 disjoint_image_ball h.1 h.2).imp
          (fun h => ⟨hz, h⟩) fun h => ⟨hz, h⟩,
        fun hz => hz.elim (fun h => h.1) fun h => h.1⟩
    · show (roundGraph X d).coupons = {w ∈ (roundGraph X d).coupons | _} ∪
        {w ∈ (roundGraph X d).coupons | _}
      rw [coupons_roundGraph]
      simp

end Unknot

section Ends

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {G : Type*} [AddCommGroup G]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {M₁ : Type u} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [IsManifold I₁ ∞ M₁] {o₁ : Manifold.Orientation I₁ M₁}
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {M₂ : Type u} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  [IsManifold I₂ ∞ M₂] {o₂ : Manifold.Orientation I₂ M₂}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- Property. The colour of a sum along edges is a colour of both graphs and of their sum. -/
theorem exists_mem_strands_of_isSphereSum {X : C}
    {T₁ : InManifold C o₁} {w₁ : singularCohomologyB ℤ ↥(T₁.support)ᶜ G 1}
    {T₂ : InManifold C o₂} {w₂ : singularCohomologyB ℤ ↥(T₂.support)ᶜ G 1}
    {T : InManifold C o} {w : singularCohomologyB ℤ ↥(T.support)ᶜ G 1}
    (h : IsSphereSum (some X) T₁ w₁ T₂ w₂ T w) :
    (∃ z ∈ T₁.strands, z.2.2.2 = X) ∧ (∃ z ∈ T₂.strands, z.2.2.2 = X) ∧
      ∃ z ∈ T.strands, z.2.2.2 = X := by
  obtain ⟨i₁, i₂, j₁, j₂, p, v, ⟨b₁, -⟩, c₁, c₂, hT, -⟩ := h
  have hp : p ≠ 0 := c₁.linearIndependent.ne_zero 0
  obtain ⟨z, hz, hz', h₁⟩ := c₁.exists_mem ‖p‖⁻¹
  obtain ⟨y, hy, -, h₂⟩ := c₂.exists_mem 0
  refine ⟨⟨z, hz, h₁⟩, ⟨y, hy, h₂⟩, _,
    (congrArg Prod.fst hT).superset (Or.inl ⟨z, ⟨hz, ?_⟩, rfl⟩), h₁⟩
  rintro ⟨x, hx, hxz⟩
  obtain rfl := b₁.2.1 (hxz.trans hz')
  rw [mem_ball_zero_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hp)]
    at hx
  exact lt_irrefl _ hx

/-- Non-example. The empty graph has no sums along edges. -/
theorem not_isSphereSum_void {X : C}
    {w₁ : singularCohomologyB ℤ ↥((InManifold.void o₁ : InManifold C o₁).support)ᶜ G 1}
    {T₂ : InManifold C o₂} {w₂ : singularCohomologyB ℤ ↥(T₂.support)ᶜ G 1}
    {T : InManifold C o} {w : singularCohomologyB ℤ ↥(T.support)ᶜ G 1} :
    ¬ IsSphereSum (some X) (InManifold.void o₁) w₁ T₂ w₂ T w := fun h => by
  obtain ⟨⟨z, hz, -⟩, -⟩ := exists_mem_strands_of_isSphereSum h
  exact hz

end Ends

section Colours

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {G : Type*} [AddCommGroup G]

/-- Non-example. Two unknots of different colours have no connected sum along their edges. -/
theorem not_isSphereSum_roundGraph {X Y : C} (hXY : X ≠ Y) (d : Bool) (Z : C)
    (w₁ : singularCohomologyB ℤ ↥((roundGraph X d).support)ᶜ G 1)
    (w₂ : singularCohomologyB ℤ ↥((roundGraph Y d).support)ᶜ G 1)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {o : Manifold.Orientation I M} (T : InManifold C o)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ G 1) :
    ¬ IsSphereSum (some Z) (roundGraph X d) w₁ (roundGraph Y d) w₂ T w := fun h => by
  obtain ⟨⟨z, hz, h1⟩, ⟨z', hz', h2⟩, -⟩ := exists_mem_strands_of_isSphereSum h
  refine hXY ?_
  rw [← ((UnknotBalls.mem_strands_iff X d).1 hz).2.2.2, h1, ← h2,
    ((UnknotBalls.mem_strands_iff Y d).1 hz').2.2.2]

end Colours

/-! ### Compatible triples -/

section Compatible

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {G : Type*} [AddCommGroup G]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {M₁ : Type u} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [IsManifold I₁ ∞ M₁] {o₁ : Manifold.Orientation I₁ M₁}
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {M₂ : Type u} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  [IsManifold I₂ ∞ M₂] {o₂ : Manifold.Orientation I₂ M₂}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- Property. Let the colour of every edge of the two graphs be in a relation `D` with the value of
the class on the meridians of the edge.  Then so it is for a sum of the two triples. -/
theorem forall_isMeridian_of_isSphereSum [T2Space M₁] [T2Space M₂] {X : Option C}
    {T₁ : InManifold C o₁} {w₁ : singularCohomologyB ℤ ↥(T₁.support)ᶜ G 1}
    {T₂ : InManifold C o₂} {w₂ : singularCohomologyB ℤ ↥(T₂.support)ᶜ G 1}
    {T : InManifold C o} {w : singularCohomologyB ℤ ↥(T.support)ᶜ G 1}
    (h : IsSphereSum X T₁ w₁ T₂ w₂ T w) {D : G → C → Prop}
    (h₁ : ∀ e Y, T₁.IsEdge e Y → ∀ μ, T₁.IsMeridian e μ →
      D (singularCohomologyB.evalLoop ℤ G (FundamentalGroup.circleLoop μ) w₁) Y)
    (h₂ : ∀ e Y, T₂.IsEdge e Y → ∀ μ, T₂.IsMeridian e μ →
      D (singularCohomologyB.evalLoop ℤ G (FundamentalGroup.circleLoop μ) w₂) Y) (e : Set M) (Y : C)
    (he : T.IsEdge e Y) (μ : C(Circle, ↥(T.support)ᶜ)) (hμ : T.IsMeridian e μ) :
    D (singularCohomologyB.evalLoop ℤ G (FundamentalGroup.circleLoop μ) w) Y := by
  obtain ⟨i₁, i₂, j₁, j₂, p, v, hg, c₁, c₂, hT, a₁, a₂⟩ := h
  obtain ⟨P, ρ, rfl, rfl, rfl⟩ := he
  obtain ⟨s, hs, h | h⟩ := exists_inner_point hg c₁ c₂ hT ρ
  · obtain ⟨μ', e₁, μ₁, h1, h2, h3, h4⟩ := exists_isMeridian_of_isGluing hg c₁ hT a₁ ρ hs h
    rw [Checks.RibbonGraph.evalLoop_eq_of_isMeridian w hμ h1, ← h4]
    exact h₁ _ _ h2 _ h3
  · obtain ⟨L, hL⟩ := exists_reverses
    have hcb : (i₂ ∘ L) '' closedBall 0 1 = i₂ '' closedBall 0 1 := by
      rw [image_comp, LinearIsometryEquiv.image_closedBall, map_zero]
    obtain ⟨μ', e₁, μ₁, h1, h2, h3, h4⟩ := exists_isMeridian_of_isGluing (isGluing_symm hg hL)
      (.comp_isometry hg.2.1.1 L (p := L.symm (-p)) (v := L.symm v) (by simpa using c₂))
      (F := T₁.figure) (by rw [comp_image_ball, comp_image_ball]; exact hT.trans (sup_comm _ _))
      (by rw [comp_image_ball]; exact a₂) ρ hs (by rwa [hcb])
    rw [Checks.RibbonGraph.evalLoop_eq_of_isMeridian w hμ h1, ← h4]
    exact h₂ _ _ h2 _ h3

/-- Property. A connected sum of two compatible triples is a compatible triple. -/
theorem isCompatible_of_isSphereSum [T2Space M₁] [T2Space M₂] (r : ℕ) [NeZero r]
    {X : Option (QuantumGroup.UnrolledSl2.WeightModuleB r)}
    {T₁ : InManifold (QuantumGroup.UnrolledSl2.WeightModuleB r) o₁}
    {w₁ : singularCohomologyB ℤ ↥(T₁.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {T₂ : InManifold (QuantumGroup.UnrolledSl2.WeightModuleB r) o₂}
    {w₂ : singularCohomologyB ℤ ↥(T₂.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {T : InManifold (QuantumGroup.UnrolledSl2.WeightModuleB r) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    (h : IsSphereSum X T₁ w₁ T₂ w₂ T w) (h₁ : CGP.IsCompatible r T₁ w₁)
    (h₂ : CGP.IsCompatible r T₂ w₂) : CGP.IsCompatible r T w :=
  forall_isMeridian_of_isSphereSum h h₁ h₂

end Compatible

/-! ### Sums of a triple with itself -/

section SelfSum

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {G : Type*} [AddCommGroup G]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {M₁ : Type u} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [IsManifold I₁ ∞ M₁] {o₁ : Manifold.Orientation I₁ M₁}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- Property. The colour of a sum of a graph with itself along edges is a colour of the graph. -/
theorem exists_mem_strands_of_isSelfSum {X : C}
    {T₁ : InManifold C o₁} {w₁ : singularCohomologyB ℤ ↥(T₁.support)ᶜ G 1}
    {T : InManifold C o} {w : singularCohomologyB ℤ ↥(T.support)ᶜ G 1}
    (h : IsSelfSum (some X) T₁ w₁ T w) : ∃ z ∈ T₁.strands, z.2.2.2 = X := by
  obtain ⟨i₁, i₂, j, p, v, -, c₁, -⟩ := h
  obtain ⟨z, hz, -, h⟩ := c₁.exists_mem 0
  exact ⟨z, hz, h⟩

/-- Non-example. The empty graph has no sum with itself along edges. -/
theorem not_isSelfSum_void {X : C}
    {w₁ : singularCohomologyB ℤ ↥((InManifold.void o₁ : InManifold C o₁).support)ᶜ G 1}
    {T : InManifold C o} {w : singularCohomologyB ℤ ↥(T.support)ᶜ G 1} :
    ¬ IsSelfSum (some X) (InManifold.void o₁) w₁ T w := fun h => by
  obtain ⟨z, hz, -⟩ := exists_mem_strands_of_isSelfSum h
  exact hz

open RibbonGraphB.InManifold in
/-- Property. Let the colour of every edge of the graph be in a relation `D` with the value of the
class on the meridians of the edge.  Then so it is for a sum of the triple with itself. -/
theorem forall_isMeridian_of_isSelfSum [T2Space M₁] {X : Option C}
    {T₁ : InManifold C o₁} {w₁ : singularCohomologyB ℤ ↥(T₁.support)ᶜ G 1}
    {T : InManifold C o} {w : singularCohomologyB ℤ ↥(T.support)ᶜ G 1}
    (h : IsSelfSum X T₁ w₁ T w) {D : G → C → Prop}
    (h₁ : ∀ e Y, T₁.IsEdge e Y → ∀ μ, T₁.IsMeridian e μ →
      D (singularCohomologyB.evalLoop ℤ G (FundamentalGroup.circleLoop μ) w₁) Y) (e : Set M) (Y : C)
    (he : T.IsEdge e Y) (μ : C(Circle, ↥(T.support)ᶜ)) (hμ : T.IsMeridian e μ) :
    D (singularCohomologyB.evalLoop ℤ G (FundamentalGroup.circleLoop μ) w) Y := by
  obtain ⟨i₁, i₂, j, p, v, ⟨b₁, b₂, hd, h2, h3, h4, h5⟩, c₁, c₂, hT, ha⟩ := h
  obtain ⟨P, ρ, rfl, rfl, rfl⟩ := he
  set O : Set M₁ := (i₁ '' closedBall 0 1 ∪ i₂ '' closedBall 0 1)ᶜ with hOdef
  have hO : IsOpen O := (((isCompact_closedBall _ _).image b₁.1.contMDiff.continuous).isClosed.union
    ((isCompact_closedBall _ _).image b₂.1.contMDiff.continuous).isClosed).isOpen_compl
  have hb : ∀ x ∈ O, x ∉ i₁ '' ball 0 1 ∪ i₂ '' ball 0 1 := fun x hx h =>
    hx (h.imp (fun h => image_mono ball_subset_closedBall h)
      fun h => image_mono ball_subset_closedBall h)
  have h0 : ∀ x, x ∉ i₁ '' ball 0 1 ∪ i₂ '' ball 0 1 → x ∈ ({i₁ 0, i₂ 0}ᶜ : Set M₁) := by
    rintro x hx (rfl | rfl)
    · exact hx (Or.inl ⟨0, mem_ball_self one_pos, rfl⟩)
    · exact hx (Or.inr ⟨0, mem_ball_self one_pos, rfl⟩)
  -- two points outside the open balls, one of them outside the closed balls, have different images
  have hne : ∀ x ∈ O, ∀ y, y ∉ i₁ '' ball 0 1 ∪ i₂ '' ball 0 1 → j x = j y → x = y := by
    intro x hx y hy hxy
    have hn : ∀ a : EuclideanSpace ℝ (Fin 3), 1 < ‖a‖ →
        EuclideanGeometry.inversion 0 1 a ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun a ha => by
      have h11 := EuclideanGeometry.dist_inversion_center (0 : EuclideanSpace ℝ (Fin 3)) a 1
      rw [dist_zero_right] at h11
      rw [mem_ball_zero_iff, h11, one_pow, dist_zero_right]
      exact (div_lt_one (one_pos.trans ha)).2 ha
    rcases (h5 x (h0 x (hb x hx)) y (h0 y hy)).1 hxy with h | ⟨a, ha0, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact h
    · refine absurd (Or.inr ⟨_, hn a (not_le.1 fun h => hx (Or.inl ?_)), rfl⟩) hy
      exact ⟨a, mem_closedBall_zero_iff.2 h, rfl⟩
    · refine absurd (Or.inl ⟨a, ?_, rfl⟩) hy
      by_contra! h
      have h1 : 1 ≤ ‖a‖ := by simpa using h
      refine hx (Or.inr ⟨_, ?_, rfl⟩)
      have h11 := EuclideanGeometry.dist_inversion_center (0 : EuclideanSpace ℝ (Fin 3)) a 1
      rw [dist_zero_right] at h11
      rw [mem_closedBall_zero_iff, h11, one_pow, dist_zero_right]
      exact (div_le_one (one_pos.trans_le h1)).2 h1
  have hstr := congrArg Prod.fst hT
  have hcou := congrArg Prod.snd hT
  have hsupp : ∀ x ∈ O, x ∈ T₁.support → j x ∈ P.graph.support := by
    intro x hx hxT
    rw [T₁.support_eq_figure] at hxT
    rw [P.graph.support_eq_figure]
    rcases hxT with ⟨z, hz, rfl⟩ | h
    · exact Or.inl ⟨_, hstr.superset ⟨z, ⟨hz, hb _ hx⟩, rfl⟩, rfl⟩
    · obtain ⟨c, hc', y, rfl⟩ := mem_iUnion₂.1 h
      exact Or.inr (mem_iUnion₂.2 ⟨_, hcou.superset ⟨c, ⟨hc', disjoint_union_right.2
        ⟨(c₁.2 c hc').mono_right (image_subset_range _ _),
          (c₂.2 c hc').mono_right (image_subset_range _ _)⟩⟩, rfl⟩, y, rfl⟩)
  have hfrom : ∀ z ∈ P.graph.strands, z.1 ∈ j '' O → ∃ z₁ ∈ T₁.strands, z₁.1 ∈ O ∧
      z = ⟨j z₁.1, mfderiv I₁ I j z₁.1 z₁.2.1, mfderiv I₁ I j z₁.1 z₁.2.2.1, z₁.2.2.2⟩ := by
    rintro z hz ⟨x, hx, hxz⟩
    obtain ⟨z₁, ⟨hz₁, hz₁'⟩, rfl⟩ := hstr.subset hz
    exact ⟨z₁, hz₁, hne x hx _ hz₁' hxz ▸ hx, rfl⟩
  -- an inner point of the edge off the sphere
  obtain ⟨s, hs, hsO⟩ : ∃ s ∈ Ioo (0 : ℝ) 1, P.chart (P.diagram.strand ρ s) ∈ j '' O := by
    obtain ⟨s, hs, hsF⟩ := exists_notMem_of_finite P ρ ((((finite_ends p).image i₁).image j).union
      (((finite_ends (-p)).image i₂).image j))
    refine ⟨s, hs, ?_⟩
    obtain ⟨z, hz, hzs, -⟩ := (P.isEdge ρ).exists_mem_strands
      ⟨_, ⟨s, Ioo_subset_Icc_self hs, rfl⟩, rfl⟩
    rw [← hzs] at hsF ⊢
    obtain ⟨z₁, ⟨hz₁, hz₁'⟩, rfl⟩ := hstr.subset hz
    rw [mem_union, not_or] at hz₁'
    refine ⟨z₁.1, fun h => h.elim ?_ ?_, rfl⟩
    · exact c₁.notMem_closedBall b₁.2.1 hz₁ hz₁'.1 fun h => hsF (Or.inl ⟨_, h, rfl⟩)
    · exact c₂.notMem_closedBall b₂.2.1 hz₁ hz₁'.2 fun h => hsF (Or.inr ⟨_, h, rfl⟩)
  obtain ⟨μ', e₁, μ₁, g1, g2, g3, g4⟩ := exists_isMeridian_of_embedding P hO
    (fun x => h2 ⟨x, h0 x (hb x x.2)⟩) (fun x hx y hy => hne x hx y (hb y hy))
    (fun x hx => h3 x (h0 x (hb x hx))) hsupp hfrom ρ hs hsO
  rw [Checks.RibbonGraph.evalLoop_eq_of_isMeridian w hμ g1, ← evalLoop_eq_of_agreeOutside ha μ₁ μ'
    (fun t => hb _ (g4 t).1) fun t => (g4 t).2]
  exact h₁ _ _ g2 _ g3

/-- Property. The sum of a compatible triple with itself is a compatible triple. -/
theorem isCompatible_of_isSelfSum [T2Space M₁] (r : ℕ) [NeZero r]
    {X : Option (QuantumGroup.UnrolledSl2.WeightModuleB r)}
    {T₁ : InManifold (QuantumGroup.UnrolledSl2.WeightModuleB r) o₁}
    {w₁ : singularCohomologyB ℤ ↥(T₁.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {T : InManifold (QuantumGroup.UnrolledSl2.WeightModuleB r) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    (h : IsSelfSum X T₁ w₁ T w) (h₁ : CGP.IsCompatible r T₁ w₁) : CGP.IsCompatible r T w :=
  forall_isMeridian_of_isSelfSum h h₁

end SelfSum

section Sum

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {G : Type*} [AddCommGroup G]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {M₁ : Type u} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [IsManifold I₁ ∞ M₁] {o₁ : Manifold.Orientation I₁ M₁}
  {M₂ : Type u} [TopologicalSpace M₂] [ChartedSpace H₁ M₂]
  [IsManifold I₁ ∞ M₂] {o₂ : Manifold.Orientation I₁ M₂}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- Link. Gluing two manifolds along the spheres of two balls is gluing their disjoint union to
itself. -/
theorem isSelfGluing_sum_iff {i₁ : EuclideanSpace ℝ (Fin 3) → M₁}
    {i₂ : EuclideanSpace ℝ (Fin 3) → M₂} {j : M₁ ⊕ M₂ → M} :
    IsSelfSum.IsGluing (o₁.sum o₂) o (Sum.inl ∘ i₁) (Sum.inr ∘ i₂) j ↔
      IsGluing o₁ o₂ o i₁ i₂ (j ∘ Sum.inl) (j ∘ Sum.inr) := by
  have hb₁ : IsBall (-(o₁.sum o₂)) (Sum.inl ∘ i₁) ↔ IsBall (-o₁) i₁ := by
    rw [IsBall, IsBall, Manifold.Orientation.neg_sum, Manifold.Orientation.preserves_inl_comp_iff,
      Sum.inl_injective.of_comp_iff]
    refine and_congr_left' (forall_congr' fun x => ?_)
    exact isLocalDiffeomorphAt_inl_comp_iff
  have hb₂ : IsBall (o₁.sum o₂) (Sum.inr ∘ i₂) ↔ IsBall o₂ i₂ := by
    rw [IsBall, IsBall, Manifold.Orientation.preserves_inr_comp_iff,
      Sum.inr_injective.of_comp_iff]
    refine and_congr_left' (forall_congr' fun x => ?_)
    exact isLocalDiffeomorphAt_inr_comp_iff
  have hd : Disjoint (range (Sum.inl ∘ i₁ : _ → M₁ ⊕ M₂)) (range (Sum.inr ∘ i₂)) := by
    rw [disjoint_iff_forall_ne]
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
    exact Sum.inl_ne_inr h
  have hl : ∀ x : M₁, Sum.inl x ∈ ({Sum.inl (i₁ 0), Sum.inr (i₂ 0)}ᶜ : Set (M₁ ⊕ M₂)) ↔
      x ≠ i₁ 0 := fun x => by simp
  have hr : ∀ y : M₂, Sum.inr y ∈ ({Sum.inl (i₁ 0), Sum.inr (i₂ 0)}ᶜ : Set (M₁ ⊕ M₂)) ↔
      y ≠ i₂ 0 := fun y => by simp
  have him : j '' {Sum.inl (i₁ 0), Sum.inr (i₂ 0)}ᶜ =
      (j ∘ Sum.inl) '' {i₁ 0}ᶜ ∪ (j ∘ Sum.inr) '' {i₂ 0}ᶜ := by
    ext q
    constructor
    · rintro ⟨x | y, h, rfl⟩
      · exact Or.inl ⟨x, (hl x).1 h, rfl⟩
      · exact Or.inr ⟨y, (hr y).1 h, rfl⟩
    · rintro (⟨x, h, rfl⟩ | ⟨y, h, rfl⟩)
      · exact ⟨Sum.inl x, (hl x).2 h, rfl⟩
      · exact ⟨Sum.inr y, (hr y).2 h, rfl⟩
  have hinv : ∀ {a : EuclideanSpace ℝ (Fin 3)}, a ≠ 0 →
      EuclideanGeometry.inversion 0 1 a ≠ 0 := fun ha => by
    simpa [EuclideanGeometry.inversion_eq_center'] using ha
  rw [IsSelfSum.IsGluing, IsGluing, hb₁, hb₂]
  refine and_congr_right fun b₁ => and_congr_right fun b₂ => ?_
  show _ ∧ IsLocalDiffeomorphOn I₁ I ∞ j {Sum.inl (i₁ 0), Sum.inr (i₂ 0)}ᶜ ∧
    (∀ x ∈ ({Sum.inl (i₁ 0), Sum.inr (i₂ 0)}ᶜ : Set (M₁ ⊕ M₂)), (o₁.sum o₂).PreservesAt o j x) ∧
    j '' {Sum.inl (i₁ 0), Sum.inr (i₂ 0)}ᶜ = univ ∧
    (∀ x ∈ ({Sum.inl (i₁ 0), Sum.inr (i₂ 0)}ᶜ : Set (M₁ ⊕ M₂)),
      ∀ y ∈ ({Sum.inl (i₁ 0), Sum.inr (i₂ 0)}ᶜ : Set (M₁ ⊕ M₂)), _) ↔ _
  rw [him]
  constructor
  · rintro ⟨-, h1, h2, h3, h4⟩
    have hj : ∀ a, a ≠ 0 → (j ∘ Sum.inl) (i₁ a) =
        (j ∘ Sum.inr) (i₂ (EuclideanGeometry.inversion 0 1 a)) := fun a ha =>
      (h4 _ ((hl _).2 (b₁.2.1.ne ha)) _ ((hr _).2 (b₂.2.1.ne (hinv ha)))).2
        (Or.inr ⟨a, ha, Or.inl ⟨rfl, rfl⟩⟩)
    refine ⟨fun x => isLocalDiffeomorphAt_comp_inl_iff.2 (h1 ⟨_, (hl x).2 x.2⟩),
      fun x hx y hy h => ?_,
      fun x => isLocalDiffeomorphAt_comp_inr_iff.2 (h1 ⟨_, (hr x).2 x.2⟩), fun x hx y hy h => ?_,
      fun x hx => (Manifold.Orientation.preservesAt_comp_inl_iff _ _ _ _ _).2 (h2 _ ((hl x).2 hx)),
      fun x hx => (Manifold.Orientation.preservesAt_comp_inr_iff _ _ _ _ _).2 (h2 _ ((hr x).2 hx)),
      h3, ?_, hj⟩
    · rcases (h4 _ ((hl x).2 hx) _ ((hl y).2 hy)).1 h with h | ⟨a, -, ⟨-, h⟩ | ⟨-, h⟩⟩
      · exact Sum.inl_injective h
      · exact absurd h Sum.inl_ne_inr
      · exact absurd h Sum.inl_ne_inr
    · rcases (h4 _ ((hr x).2 hx) _ ((hr y).2 hy)).1 h with h | ⟨a, -, ⟨h, -⟩ | ⟨h, -⟩⟩
      · exact Sum.inr_injective h
      · exact absurd h Sum.inr_ne_inl
      · exact absurd h Sum.inr_ne_inl
    · refine Subset.antisymm ?_ ?_
      · rintro _ ⟨⟨x, hx, rfl⟩, ⟨y, hy, hxy⟩⟩
        rcases (h4 _ ((hl x).2 hx) _ ((hr y).2 hy)).1 hxy.symm with h | ⟨a, ha, ⟨h, -⟩ | ⟨h, -⟩⟩
        · exact absurd h Sum.inl_ne_inr
        · exact ⟨_, ⟨a, ha, rfl⟩, congrArg j h.symm⟩
        · exact absurd h Sum.inr_ne_inl
      · rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        exact ⟨⟨_, b₁.2.1.ne ha, rfl⟩, ⟨_, b₂.2.1.ne (hinv ha), (hj a ha).symm⟩⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    -- a point of the first manifold and a point of the second with the same image
    have key : ∀ x ≠ i₁ 0, ∀ y ≠ i₂ 0, j (Sum.inl x) = j (Sum.inr y) →
        ∃ a ≠ 0, x = i₁ a ∧ y = i₂ (EuclideanGeometry.inversion 0 1 a) := by
      intro x hx y hy hxy
      obtain ⟨_, ⟨a, ha, rfl⟩, hax⟩ := h8.subset ⟨⟨x, hx, rfl⟩, ⟨y, hy, hxy.symm⟩⟩
      obtain rfl := h2 (b₁.2.1.ne ha) hx hax
      exact ⟨a, ha, rfl, h4 hy (b₂.2.1.ne (hinv ha)) (hxy.symm.trans (h9 a ha))⟩
    refine ⟨hd, ?_, ?_, h7, ?_⟩
    · rintro ⟨x | y, h⟩
      · exact isLocalDiffeomorphAt_comp_inl_iff.1 (h1 ⟨x, (hl x).1 h⟩)
      · exact isLocalDiffeomorphAt_comp_inr_iff.1 (h3 ⟨y, (hr y).1 h⟩)
    · rintro (x | y) h
      · exact (Manifold.Orientation.preservesAt_comp_inl_iff _ _ _ _ _).1 (h5 x ((hl x).1 h))
      · exact (Manifold.Orientation.preservesAt_comp_inr_iff _ _ _ _ _).1 (h6 y ((hr y).1 h))
    · rintro (x | x) hx (y | y) hy
      · refine ⟨fun h => Or.inl (congrArg _ (h2 ((hl x).1 hx) ((hl y).1 hy) h)), ?_⟩
        rintro (h | ⟨a, -, ⟨-, h⟩ | ⟨-, h⟩⟩)
        · rw [h]
        · exact absurd h Sum.inl_ne_inr
        · exact absurd h Sum.inl_ne_inr
      · constructor
        · intro h
          obtain ⟨a, ha, rfl, rfl⟩ := key x ((hl x).1 hx) y ((hr y).1 hy) h
          exact Or.inr ⟨a, ha, Or.inl ⟨rfl, rfl⟩⟩
        · rintro (h | ⟨a, ha, ⟨h, h'⟩ | ⟨h, -⟩⟩)
          · exact absurd h Sum.inl_ne_inr
          · rw [h, h']
            exact h9 a ha
          · exact absurd h Sum.inr_ne_inl
      · constructor
        · intro h
          obtain ⟨a, ha, rfl, rfl⟩ := key y ((hl y).1 hy) x ((hr x).1 hx) h.symm
          exact Or.inr ⟨a, ha, Or.inr ⟨rfl, rfl⟩⟩
        · rintro (h | ⟨a, ha, ⟨h, -⟩ | ⟨h, h'⟩⟩)
          · exact absurd h Sum.inr_ne_inl
          · exact absurd h Sum.inr_ne_inl
          · rw [h, h']
            exact (h9 a ha).symm
      · refine ⟨fun h => Or.inl (congrArg _ (h4 ((hr x).1 hx) ((hr y).1 hy) h)), ?_⟩
        rintro (h | ⟨a, -, ⟨h, -⟩ | ⟨h, -⟩⟩)
        · rw [h]
        · exact absurd h Sum.inr_ne_inl
        · exact absurd h Sum.inr_ne_inl

/-- Link. A connected sum of two triples is a sum of their disjoint union with itself. -/
theorem isSelfSum_of_isSphereSum {X : Option C}
    {T₁ : InManifold C o₁} {w₁ : singularCohomologyB ℤ ↥(T₁.support)ᶜ G 1}
    {T₂ : InManifold C o₂} {w₂ : singularCohomologyB ℤ ↥(T₂.support)ᶜ G 1}
    {T : InManifold C o} {w : singularCohomologyB ℤ ↥(T.support)ᶜ G 1}
    (h : IsSphereSum X T₁ w₁ T₂ w₂ T w) {T' : InManifold C (o₁.sum o₂)}
    {w' : singularCohomologyB ℤ ↥(T'.support)ᶜ G 1}
    (hT' : T'.figure = outside I₁ T₁.figure ∅ Sum.inl ⊔ outside I₁ T₂.figure ∅ Sum.inr)
    (h₁ : AgreeOutside ∅ Sum.inl w₁ w') (h₂ : AgreeOutside ∅ Sum.inr w₂ w') :
    IsSelfSum X T' w' T w := by
  obtain ⟨i₁, i₂, j₁, j₂, p, v, hg, c₁, c₂, hT, a₁, a₂⟩ := h
  have hl : IsLocalDiffeomorph I₁ I₁ ∞ (Sum.inl : M₁ → M₁ ⊕ M₂) :=
    fun x => isLocalDiffeomorphAt_inl x
  have hr : IsLocalDiffeomorph I₁ I₁ ∞ (Sum.inr : M₂ → M₁ ⊕ M₂) :=
    fun x => isLocalDiffeomorphAt_inr x
  obtain ⟨hP₁, hP₂⟩ := preimage_support hT'
  have hg' : IsSelfSum.IsGluing (o₁.sum o₂) o (Sum.inl ∘ i₁) (Sum.inr ∘ i₂) (Sum.elim j₁ j₂) :=
    isSelfGluing_sum_iff.2 hg
  refine ⟨Sum.inl ∘ i₁, Sum.inr ∘ i₂, Sum.elim j₁ j₂, p, v, hg', ?_, ?_, ?_, ?_⟩
  · rw [hT']
    exact c₁.embedding hg.1.1 hl Sum.inl_injective (disjoint_points_outside_inr _)
  · rw [hT', sup_comm]
    exact c₂.embedding hg.2.1.1 hr Sum.inr_injective (disjoint_points_outside_inl _)
  · rw [image_comp, image_comp, hT', outside_sum]
    exact hT
  · rw [image_comp, image_comp]
    refine agreeOutside_sum hP₁ hP₂ (i₁ 0) (i₂ 0) ?_ h₁ h₂ a₁ a₂
    refine hg'.2.2.2.1.contMDiffOn.continuousOn.mono ?_
    rintro x hx (rfl | rfl)
    · exact hx (Or.inr (Or.inl ⟨_, ⟨0, mem_ball_self one_pos, rfl⟩, rfl⟩))
    · exact hx (Or.inr (Or.inr ⟨_, ⟨0, mem_ball_self one_pos, rfl⟩, rfl⟩))

end Sum

section TwoUnknots

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {G : Type*} [AddCommGroup G]

open TwoUnknots

/-- Example. Take two 3-spheres with one unknot in each, of the same colour.  The sum of this triple
with itself along the two unknots is the unknot of the 3-sphere. -/
theorem exists_isSelfSum_twoUnknots (X : C) (d : Bool)
    (w : singularCohomologyB ℤ ↥((roundGraph X d).support)ᶜ G 1) :
    ∃ w', IsSelfSum (some X) (twoUnknots X d) w' (roundGraph X d) w := by
  obtain ⟨h₁, h₂⟩ := preimage_support (figure_twoUnknots X d)
  have hr : ∀ x : ↥((twoUnknots X d).support)ᶜ,
      Sum.elim id id x.1 ∈ ((roundGraph X d).support)ᶜ := by
    rintro ⟨x | x, hx⟩ h
    · exact hx (h₁.superset h)
    · exact hx (h₂.superset h)
  refine ⟨singularCohomologyB.map ℤ G 1 ⟨fun x => ⟨Sum.elim id id x.1, hr x⟩, by fun_prop⟩ w,
    isSelfSum_of_isSphereSum (isSphereSum_roundGraph X d w) (figure_twoUnknots X d) ?_ ?_⟩
  · refine agreeOutside_of_continuousOn continuous_inl.continuousOn
      (fun x hx h => hx (Or.inl (h₁.subset h))) fun ι κ hι hκ => ?_
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
    congr 2
    refine ContinuousMap.ext fun x => Subtype.ext ((hι x).trans ?_)
    show x.1 = Sum.elim id id (κ x).1
    rw [hκ]
    rfl
  · refine agreeOutside_of_continuousOn continuous_inr.continuousOn
      (fun x hx h => hx (Or.inl (h₂.subset h))) fun ι κ hι hκ => ?_
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
    congr 2
    refine ContinuousMap.ext fun x => Subtype.ext ((hι x).trans ?_)
    show x.1 = Sum.elim id id (κ x).1
    rw [hκ]
    rfl

end TwoUnknots

section Handle

variable (C : Type*) [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {G : Type*} [AddCommGroup G]

open SphereHandle

/-- Example. The sum of the 3-sphere with itself is the product of the 2-sphere and the circle, with
any class: there is no condition on the value of the class on the circle. -/
theorem exists_isSelfSum_sphere : ∃ o : Manifold.Orientation ((𝓡 2).prod (𝓡 1))
    (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle),
    ∀ w : singularCohomologyB ℤ ↥((InManifold.void o : InManifold C o).support)ᶜ G 1,
      IsSelfSum none (InManifold.void (Manifold.sphereOrientation 3) : InManifold C _)
        (0 : singularCohomologyB ℤ _ G 1) (InManifold.void o) w := by
  obtain ⟨o, ho⟩ := exists_isGluing
  refine ⟨o, fun w => ⟨_, _, _, 0, 0, ho, isArc_none_iff.2 ?_, isArc_none_iff.2 ?_, ?_, ?_⟩⟩
  · simp [points, InManifold.figure, InManifold.void]
  · simp [points, InManifold.figure, InManifold.void]
  · simp [outside, move, InManifold.figure, InManifold.void]
  · have he : Topology.IsEmbedding (chart true) :=
      (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
        (isLocalDiffeomorph_chart true).contMDiff.continuous (injective_chart true)
        (isLocalDiffeomorph_chart true).isOpenMap).isEmbedding
    refine agreeOutside_of_continuousOn (ho.2.2.2.1.contMDiffOn.continuousOn.mono ?_)
      (fun x _ hx => (InManifold.void_support o).subset hx) fun ι κ hι hκ => ?_
    · rintro x hx (rfl | rfl)
      · exact hx (Or.inr (Or.inl ⟨0, mem_ball_self one_pos, rfl⟩))
      · exact hx (Or.inr (Or.inr ⟨0, mem_ball_self one_pos, rfl⟩))
    · rw [map_zero]
      -- the class is pulled back from punctured space, which is simply connected
      have := SmoothEulerStructure.Locus.simplyConnectedSpace_ne_zero
      have hsub := subsingleton_singularCohomology_one ℤ (A := G)
        (X := {v : EuclideanSpace ℝ (Fin 3) // v ≠ 0})
      have hx : ∀ x : ↥((InManifold.void (Manifold.sphereOrientation 3) : InManifold C _).support ∪
          ((chart false ∘ shrink) '' ball 0 1 ∪ (chart true ∘ shrink) '' ball 0 1))ᶜ,
          x.1 ∈ range (chart true) ∧ x.1 ≠ chart true 0 := fun x => by
        refine ⟨(range_chart true).superset fun h =>
          x.2 (Or.inr (Or.inl ⟨0, mem_ball_self one_pos, ?_⟩)),
          fun h => x.2 (Or.inr (Or.inr ⟨0, mem_ball_self one_pos, ?_⟩))⟩
        · rw [Function.comp_apply, shrink_zero]
          exact h.symm
        · rw [Function.comp_apply, shrink_zero]
          exact h.symm
      have hk : ∀ x, chart true (he.toHomeomorph.symm ⟨_, (hx x).1⟩) = x.1 := fun x =>
        congrArg Subtype.val (he.toHomeomorph.apply_symm_apply ⟨_, (hx x).1⟩)
      let k : C(_, {v : EuclideanSpace ℝ (Fin 3) // v ≠ 0}) :=
        ⟨fun x => ⟨he.toHomeomorph.symm ⟨_, (hx x).1⟩, fun h => (hx x).2 (by rw [← hk, h])⟩,
          by fun_prop⟩
      let W : C({v : EuclideanSpace ℝ (Fin 3) // v ≠ 0},
          ↥((InManifold.void o : InManifold C o).support)ᶜ) :=
        ⟨fun v => ⟨wrap v, fun h => (InManifold.void_support o).subset h⟩, .subtype_mk
          (continuous_iff_continuousAt.2 fun v => ((isLocalDiffeomorphAt_wrap
            v.2).contMDiffAt.continuousAt.comp continuous_subtype_val.continuousAt)) _⟩
      have e : κ = W.comp k := ContinuousMap.ext fun x => Subtype.ext ((hκ x).trans (by
        rw [← hk, handleMap_chart]
        rfl))
      rw [e, singularCohomologyB.map_comp, LinearMap.comp_apply,
        Subsingleton.elim (singularCohomologyB.map ℤ G 1 W w) 0, map_zero]

end Handle

end Published5.SphereSumTest
