/-
Lifts of the tetrahedra of an ideal triangulation of a hyperbolic manifold.
-/
import Canon.Bridge.Proofs.TuraevViro.CuspSurface
import Canon.Bridge.Proofs.TuraevViro.Gluing
import Canon.Hyperbolic.SimplexSign
import Canon.Lemmas.Hyperbolic.IdealMoebius
import Canon.Lemmas.Hyperbolic.IdealVertex
import Canon.Lemmas.Hyperbolic.ShapeParameter
import Canon.Lemmas.Hyperbolic.StructureTransport
import Canon.Lemmas.ThreeDIndex.Gluing
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.ThreeDIndex.Invariance.Proofs.Efficient.LiftSystem
import Canon.ThreeDIndex.Subordinate
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Lifts of the tetrahedra

In a compact manifold with a complete hyperbolic structure on the interior, every tetrahedron of an
oriented ideal triangulation lifts through every point over one of its points, uniquely.  A lift
has a unique neighbour across each of its sides, sharing its ideal vertices, and two lifts of one
tetrahedron differ by an element of the group.  So lifts with ideal vertices, embedded with shapes
in the closed upper half plane, form a lift system.

## Main results

* `SpineCalculus.exists_lift_through`, `SpineCalculus.lift_ext`: lifts through a point.
* `SpineCalculus.existsUnique_isGlued`: the neighbour across a side.
* `SpineCalculus.vert_eq_of_isGlued`: ideal vertices pass across a side.
* `SpineCalculus.liftSystem`: the lift system of lifts with ideal vertices.
-/

noncomputable section

open Function Hyperbolic TuraevViro TuraevViro.GluedTetrahedra Filter
open scoped Manifold Topology OnePoint

namespace SpineCalculus

/-- The punctured tetrahedron is convex. -/
theorem convex_puncturedTetrahedron : Convex ℝ puncturedTetrahedron := by
  rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ a b ha hb hab
  exact ⟨convex_stdSimplex ℝ (Fin 4) hx hy ha hb hab,
    fun i => convex_Iio (2 / 3 : ℝ) (hx' i) (hy' i) ha hb hab⟩

/-- The centre of the punctured tetrahedron. -/
def centre : puncturedTetrahedron :=
  ⟨fun _ => 1 / 4, ⟨fun _ => by norm_num, by norm_num [Fin.sum_univ_four]⟩, fun _ => by norm_num⟩

/-- Renaming the coordinates keeps the punctured tetrahedron. -/
theorem comp_mem_puncturedTetrahedron (σ : Equiv.Perm (Fin 4)) {x : Fin 4 → ℝ}
    (hx : x ∈ puncturedTetrahedron) : x ∘ σ ∈ puncturedTetrahedron :=
  ⟨⟨fun i => hx.1.1 (σ i), (Equiv.sum_comp σ x).trans hx.1.2⟩, fun i => hx.2 (σ i)⟩

/-- A point of the punctured tetrahedron with renamed coordinates. -/
def renamePunctured (σ : Equiv.Perm (Fin 4)) (x : puncturedTetrahedron) : puncturedTetrahedron :=
  ⟨x.1 ∘ σ, comp_mem_puncturedTetrahedron σ x.2⟩

/-- Renaming the coordinates is continuous. -/
theorem continuous_renamePunctured (σ : Equiv.Perm (Fin 4)) : Continuous (renamePunctured σ) :=
  Continuous.subtype_mk (show Continuous fun x : puncturedTetrahedron => x.1 ∘ σ from
    continuous_pi fun i => (continuous_apply (σ i)).comp continuous_subtype_val) _

/-- The middle of an edge. -/
def puncturedMiddle (a b : Fin 4) (hab : a ≠ b) : puncturedTetrahedron :=
  ⟨fun i => if i = a ∨ i = b then 1 / 2 else 0,
    ⟨fun i => by dsimp only; split_ifs <;> norm_num, by
      revert hab
      fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_four] <;> norm_num⟩,
    fun i => by dsimp only; split_ifs <;> norm_num⟩

/-- Renaming carries middles of edges to middles of edges. -/
theorem renamePunctured_puncturedMiddle (σ : Equiv.Perm (Fin 4)) {a b : Fin 4} (hab : a ≠ b) :
    renamePunctured σ.symm (puncturedMiddle a b hab) = puncturedMiddle (σ a) (σ b) (σ.injective.ne
        hab) := by
  refine Subtype.ext (funext fun i => ?_)
  simp [renamePunctured, puncturedMiddle, Equiv.symm_apply_eq]

/-- Points on the side opposite to `b` tending to the truncation triangle at `a`. -/
def nearCorner (a b : Fin 4) (hab : a ≠ b) (n : ℕ) : puncturedTetrahedron :=
  ⟨fun i => if i = a then 2 / 3 - (1 : ℝ) / (3 * (n + 1)) else
      if i = b then 0 else 1 / 6 + (1 : ℝ) / (6 * (n + 1)), by
    have h1 : (1 : ℝ) / (3 * (n + 1)) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
    have h2 : (1 : ℝ) / (6 * (n + 1)) = 1 / (3 * (n + 1)) / 2 := by field_simp; ring
    have h3 : (0 : ℝ) < 1 / (3 * (n + 1)) := by positivity
    refine ⟨⟨fun i => by dsimp only; split_ifs <;> linarith, ?_⟩,
      fun i => by dsimp only; split_ifs <;> linarith⟩
    revert hab
    fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_four] <;> linarith⟩

/-- The limit of the points near a corner. -/
def nearCornerLimit (a b : Fin 4) : Fin 4 → ℝ :=
  fun i => if i = a then 2 / 3 else if i = b then 0 else 1 / 6

/-- The limit of the points near a corner is in the simplex. -/
theorem nearCornerLimit_mem_stdSimplex {a b : Fin 4} (hab : a ≠ b) :
    nearCornerLimit a b ∈ stdSimplex ℝ (Fin 4) := by
  refine ⟨fun i => by unfold nearCornerLimit; split_ifs <;> norm_num, ?_⟩
  revert hab
  fin_cases a <;> fin_cases b <;> simp [nearCornerLimit, Fin.sum_univ_four] <;> norm_num

/-- The points near a corner tend to their limit. -/
theorem tendsto_nearCorner {a b : Fin 4} (hab : a ≠ b) :
    Tendsto (nearCorner a b hab) atTop (comap Subtype.val (𝓝 (nearCornerLimit a b))) := by
  have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  rw [tendsto_comap_iff, tendsto_pi_nhds]
  intro i
  simp only [comp_apply, nearCorner, nearCornerLimit]
  split_ifs
  · have := (h0.const_mul (-(1 / 3 : ℝ))).const_add (2 / 3)
    simp only [mul_zero, add_zero] at this
    exact this.congr fun n => by simp only [one_div, mul_inv]; ring
  · exact tendsto_const_nhds
  · have := (h0.const_mul (1 / 6 : ℝ)).const_add (1 / 6)
    simp only [mul_zero, add_zero] at this
    exact this.congr fun n => by simp only [one_div, mul_inv]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {T : GluedTetrahedra M} {S : CompleteStructure ↥((𝓡∂ 3).interior M)}

/-- A lift is determined by its tetrahedron and its value at one point. -/
theorem lift_ext {L L' : T.Lift S} (ht : L.tet = L'.tet) (x₀ : puncturedTetrahedron)
    (hx : L.map x₀ = L'.map x₀) : L = L' := by
  obtain ⟨t, f, hf⟩ := L
  obtain ⟨t', f', hf'⟩ := L'
  obtain rfl : t = t' := ht
  have : PreconnectedSpace puncturedTetrahedron :=
    isPreconnected_iff_preconnectedSpace.1 convex_puncturedTetrahedron.isPreconnected
  have he : f = f' := DFunLike.coe_injective <|
    S.proj_isQuotientCoveringMap.isCoveringMap.eq_of_comp_eq f.continuous f'.continuous
      (funext fun x => Subtype.ext ((hf x).trans (hf' x).symm)) x₀ hx
  subst he
  rfl

/-- Two lifts of one tetrahedron differ by an element of the group. -/
theorem exists_deck {L L' : T.Lift S} (ht : L.tet = L'.tet) :
    ∃ γ ∈ S.Γ, ∀ x, L'.map x = γ (L.map x) := by
  have he : S.proj (L'.map centre) = S.proj (L.map centre) :=
    Subtype.ext (((L'.proj_map centre).trans (by rw [ht])).trans (L.proj_map centre).symm)
  obtain ⟨⟨γ, hγ⟩, hγc⟩ := Quotient.exact (S.homeomorph.symm.injective he)
  refine ⟨γ, hγ, fun x => ?_⟩
  have hp : ∀ p : UpperHalfSpace, S.proj (γ p) = S.proj p := fun p =>
    congrArg S.homeomorph.symm (Quotient.sound ⟨⟨γ, hγ⟩, rfl⟩)
  let N : T.Lift S := ⟨L.tet, ⟨fun x => γ (L.map x), γ.continuous.comp L.map.continuous⟩,
    fun x => (congrArg Subtype.val (hp _)).trans (L.proj_map x)⟩
  have : N = L' := lift_ext (L := N) ht centre hγc
  rw [← this]
  rfl

/-- The limit at a corner of a lift is unique. -/
theorem vert_unique {L : T.Lift S} {v : Fin 4 → OnePoint ℂ} (hv : L.HasIdealVertices v)
    {a : Fin 4} {w : OnePoint ℂ}
    (hw : ∀ y ∈ stdSimplex ℝ (Fin 4), y a = 2 / 3 →
      Tendsto L.map (comap Subtype.val (𝓝 y)) (idealNhds w)) : v a = w := by
  have hab : a ≠ a + 1 := (by decide : ∀ a : Fin 4, a ≠ a + 1) a
  have hy : nearCornerLimit a (a + 1) a = 2 / 3 := if_pos rfl
  exact eq_of_tendsto_idealNhds
    ((hv a _ (nearCornerLimit_mem_stdSimplex hab) hy).comp (tendsto_nearCorner hab))
    ((hw _ (nearCornerLimit_mem_stdSimplex hab) hy).comp (tendsto_nearCorner hab))

/-- Lifts of one tetrahedron have vertices moved by a Möbius transformation. -/
theorem exists_smul_vert {v : T.Lift S → Fin 4 → OnePoint ℂ}
    (hv : ∀ L : T.Lift S, L.HasIdealVertices (v L)) (hS : S.IsOriented) {L L' : T.Lift S}
    (ht : L.tet = L'.tet) :
    ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℂ,
      ∀ a, v L' a = Matrix.SpecialLinearGroup.toGL g • v L a := by
  obtain ⟨γ, hγ, hmap⟩ := exists_deck ht
  obtain ⟨g, rfl⟩ := hS hγ
  refine ⟨g, fun a => vert_unique (hv L') fun y hy hya => ?_⟩
  exact ((tendsto_smul_idealNhds g _).comp (hv L a y hy hya)).congr fun x => (hmap x).symm

/-- Glued lifts share the vertices of their common side. -/
theorem vert_eq_of_isGlued {v : T.Lift S → Fin 4 → OnePoint ℂ}
    (hv : ∀ L : T.Lift S, L.HasIdealVertices (v L)) {L L' : T.Lift S} {b a : Fin 4}
    (hg : L.IsGlued b L') (hab : a ≠ b) : v L' (T.gluingPerm L.tet b a) = v L a := by
  set σ := T.gluingPerm L.tet b
  have hu : ∀ n, L'.map (renamePunctured σ.symm (nearCorner a b hab n)) =
      L.map (nearCorner a b hab n) := fun n =>
    hg.2 _ _ (by simp [nearCorner, hab.symm]) rfl
  have hlim : Tendsto (fun n => renamePunctured σ.symm (nearCorner a b hab n)) atTop
      (comap Subtype.val (𝓝 (nearCornerLimit a b ∘ σ.symm))) := by
    rw [tendsto_comap_iff]
    have h := tendsto_comap_iff.1 (tendsto_nearCorner hab)
    exact tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.1 h (σ.symm i)
  have hy : nearCornerLimit a b ∘ σ.symm ∈ stdSimplex ℝ (Fin 4) :=
    ⟨fun i => (nearCornerLimit_mem_stdSimplex hab).1 _,
      (Equiv.sum_comp σ.symm (nearCornerLimit a b)).trans (nearCornerLimit_mem_stdSimplex hab).2⟩
  exact eq_of_tendsto_idealNhds
    (((hv L' (σ a) _ hy (by simp [nearCornerLimit])).comp hlim).congr hu)
    ((hv L a _ (nearCornerLimit_mem_stdSimplex hab) (if_pos rfl)).comp (tendsto_nearCorner hab))

omit [ChartedSpace (EuclideanHalfSpace 3) M] in
/-- Glued sides carry the same points. -/
theorem mk_eq_mk_renamePoint {t : T.Tet} {b : Fin 4} {x : puncturedTetrahedron}
    (hx : x.1 b = 0) :
    Quot.mk (GlueStep T.side T.perm T.ideal)
        ⟨(T.neighbourSide t b).1, (renamePunctured (T.gluingPerm t b).symm x).1,
          (renamePunctured (T.gluingPerm t b).symm x).2.1,
          fun a _ => ((renamePunctured (T.gluingPerm t b).symm x).2.2 a).le⟩ =
      Quot.mk _ ⟨t, x.1, x.2.1, fun a _ => (x.2.2 a).le⟩ := by
  obtain ⟨f, i, h⟩ := T.exists_side_eq (t, b)
  obtain ⟨rfl, rfl⟩ : (T.side (f, i)).1 = t ∧ (T.side (f, i)).2 = b := by simp [h]
  have hperm : ∀ j, (T.perm f).symm (T.perm f j) = j := fun j => (T.perm f).symm_apply_apply j
  cases i
  · refine (Quot.sound ?_).symm
    refine ⟨f, rfl, hx, ?_, ?_⟩
    · rw [T.neighbourSide_side_false]
    · show x.1 ∘ (T.gluingPerm _ _).symm = x.1 ∘ (T.perm f).symm
      rw [T.gluingPerm_side_false]
  · refine Quot.sound ?_
    refine ⟨f, ?_, ?_, rfl, ?_⟩
    · rw [T.neighbourSide_side_true]
    · show x.1 ((T.gluingPerm _ _).symm (T.side (f, false)).2) = 0
      rw [T.gluingPerm_side_true, Equiv.symm_symm, T.perm_apex]
      exact hx
    · show x.1 = (x.1 ∘ (T.gluingPerm _ _).symm) ∘ (T.perm f).symm
      rw [T.gluingPerm_side_true, Equiv.symm_symm]
      exact funext fun j => by simp

section

variable [T2Space M] [CompactSpace M]

/-- The points of a tetrahedron off the truncation triangles lie in the interior. -/
theorem homeo_mem_interior (t : T.Tet) (x : puncturedTetrahedron) :
    T.homeo (Quot.mk _ ⟨t, x.1, x.2.1, fun a _ => (x.2.2 a).le⟩) ∈ (𝓡∂ 3).interior M := by
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 3) // 0 ≤ x 0})
  have hman : Canon.IsTopologicalManifoldWithBoundary 3 M :=
    ⟨inferInstance, ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M,
      fun x => ⟨chartAt _ x, mem_chart_source _ x⟩⟩
  rw [← ModelWithCorners.compl_boundary, Set.mem_compl_iff, ← Canon.manifoldBoundary_eq_boundary,
    ← T.toOtherGluing.image_truncationTriangles_eq_manifoldBoundary
      (T.otherSpaceHomeomorph.symm.trans T.homeo) hman]
  rintro ⟨_, ⟨q, rfl, a, -, ha⟩, hy⟩
  have he : Quot.mk T.toOtherGluing.PointRel q = T.otherSpaceHomeomorph
      (Quot.mk _ ⟨t, x.1, x.2.1, fun a _ => (x.2.2 a).le⟩) :=
    (T.otherSpaceHomeomorph.apply_symm_apply _).symm.trans
      (congrArg T.otherSpaceHomeomorph (T.homeo.injective hy))
  have hc := congrArg (Quot.lift (fun p => ∃ c, T.toOtherGluing.OnCusp c p) fun _ _ h =>
    propext (exists_congr fun c =>
      Canon.TetrahedralGluing.onCusp_iff_of_pointRel (c := c) h)) he
  obtain ⟨c, b, -, hb⟩ := hc.mp ⟨_, a, rfl, ha⟩
  exact (x.2.2 b).ne hb

/-- A lift through every point over a point of the tetrahedron. -/
theorem exists_lift_through (t : T.Tet) (x₀ : puncturedTetrahedron) (q : UpperHalfSpace)
    (hq : (S.proj q : M) = T.homeo (Quot.mk _ ⟨t, x₀.1, x₀.2.1, fun a _ => (x₀.2.2 a).le⟩)) :
    ∃ L : T.Lift S, L.tet = t ∧ L.map x₀ = q := by
  have := convex_puncturedTetrahedron.contractibleSpace ⟨_, centre.2⟩
  have : LocallyPathConnectedSpace puncturedTetrahedron :=
    convex_puncturedTetrahedron.locallyPathConnectedSpace
  let f : C(puncturedTetrahedron, ↥((𝓡∂ 3).interior M)) :=
    ⟨fun x => ⟨_, homeo_mem_interior t x⟩, Continuous.subtype_mk (T.homeo.continuous.comp
      (continuous_quot_mk.comp ((continuous_sigmaMk
        (σ := fun t => truncatedTetrahedron (T.ideal t)) (i := t)).comp
          (continuous_subtype_val.subtype_mk _)))) _⟩
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ :=
    S.proj_isQuotientCoveringMap.isCoveringMap.existsUnique_continuousMap_lifts f x₀ q
      (Subtype.ext hq)
  exact ⟨⟨t, F, fun x => congrArg Subtype.val (congrFun hF x)⟩, rfl, hF0⟩

/-- Every tetrahedron has a lift. -/
theorem exists_lift (t : T.Tet) : ∃ L : T.Lift S, L.tet = t := by
  obtain ⟨o, ho⟩ := S.homeomorph.symm.surjective ⟨_, homeo_mem_interior t centre⟩
  obtain ⟨q, rfl⟩ := Quotient.mk_surjective o
  obtain ⟨L, hL, -⟩ := exists_lift_through t centre q (congrArg Subtype.val ho)
  exact ⟨L, hL⟩

/-- A lift has exactly one neighbour across each side. -/
theorem existsUnique_isGlued (L : T.Lift S) (b : Fin 4) :
    ∃! L' : T.Lift S, L.IsGlued b L' := by
  set σ := T.gluingPerm L.tet b with hσ
  let x₀ : puncturedTetrahedron := ⟨fun i => if i = b then 0 else 1 / 3,
    ⟨fun i => by dsimp only; split_ifs <;> norm_num, by
      fin_cases b <;> simp [Fin.sum_univ_four] <;> norm_num⟩,
    fun i => by dsimp only; split_ifs <;> norm_num⟩
  have hx₀ : x₀.1 b = 0 := if_pos rfl
  have hover : ∀ x : puncturedTetrahedron, x.1 b = 0 → (S.proj (L.map x) : M) = T.homeo (Quot.mk _
      ⟨(T.neighbourSide L.tet b).1, (renamePunctured σ.symm x).1, (renamePunctured σ.symm x).2.1,
        fun a _ => ((renamePunctured σ.symm x).2.2 a).le⟩) := fun x hx =>
    (L.proj_map x).trans (congrArg T.homeo (mk_eq_mk_renamePoint hx).symm)
  obtain ⟨L', ht, hL'⟩ := exists_lift_through _ (renamePunctured σ.symm x₀) (L.map x₀) (hover x₀
      hx₀)
  refine ⟨L', ⟨ht, fun x y hx hy => ?_⟩, fun N hN => lift_ext (hN.1.trans ht.symm)
    (renamePunctured σ.symm x₀) ((hN.2 x₀ _ hx₀ rfl).trans hL'.symm)⟩
  obtain rfl : y = renamePunctured σ.symm x := Subtype.ext hy
  let A : Set puncturedTetrahedron := {x | x.1 b = 0}
  have hA : IsPreconnected A := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
    have : (Subtype.val '' A : Set (Fin 4 → ℝ)) =
        puncturedTetrahedron ∩ {x | x b = 0} := by
      ext z
      exact ⟨fun ⟨w, hw, e⟩ => e ▸ ⟨w.2, hw⟩, fun ⟨h1, h2⟩ => ⟨⟨z, h1⟩, h2, rfl⟩⟩
    rw [this]
    exact (convex_puncturedTetrahedron.inter
      (convex_hyperplane (LinearMap.proj b).isLinear 0)).isPreconnected
  refine S.proj_isQuotientCoveringMap.isCoveringMap.eqOn_of_comp_eqOn (s := A)
    (g₁ := fun x => L'.map (renamePunctured σ.symm x)) (g₂ := L.map) hA
    (L'.map.continuous.comp (continuous_renamePunctured _)).continuousOn
        L.map.continuous.continuousOn
    (fun z hz => Subtype.ext ?_) (show x₀ ∈ A from hx₀) hL' (show x ∈ A from hx)
  exact (L'.proj_map (renamePunctured σ.symm z)).trans (by rw [ht]; exact (hover z hz).symm)

/-- The neighbour of a lift across a side. -/
def neighbourLift (L : T.Lift S) (b : Fin 4) : T.Lift S :=
  (existsUnique_isGlued L b).choose

/-- The neighbour is glued along the side. -/
theorem isGlued_neighbourLift (L : T.Lift S) (b : Fin 4) : L.IsGlued b (neighbourLift L b) :=
  (existsUnique_isGlued L b).choose_spec.1

/-- A lift glued along the side is the neighbour. -/
theorem eq_neighbourLift {L L' : T.Lift S} {b : Fin 4} (hg : L.IsGlued b L') :
    L' = neighbourLift L b :=
  (existsUnique_isGlued L b).choose_spec.2 _ hg

/-- Gluing is symmetric. -/
theorem neighbourLift_neighbourLift (L : T.Lift S) (b : Fin 4) :
    neighbourLift (neighbourLift L b) (T.neighbourSide L.tet b).2 = L := by
  obtain ⟨ht, hg⟩ := isGlued_neighbourLift L b
  refine (eq_neighbourLift ⟨?_, fun x y hx hy => ?_⟩).symm
  · rw [ht, T.neighbourSide_neighbourSide]
  · rw [ht, T.gluingPerm_neighbourSide] at hy
    refine (hg y x ?_ ?_).symm
    · rw [hy, comp_apply, Equiv.symm_symm, T.gluingPerm_apply_self]
      exact hx
    · rw [hy]
      exact funext fun j => by simp

/-- A lift with an even ordering, turned around the edge of its first two vertices. -/
def turnLift (h : T.IsOrientedIdeal)
    (x : T.Lift S × {π : Equiv.Perm (Fin 4) // Equiv.Perm.sign π = 1}) :
    T.Lift S × {π : Equiv.Perm (Fin 4) // Equiv.Perm.sign π = 1} :=
  (neighbourLift x.1 (x.2.1 2), (nextWedge h (x.1.tet, x.2)).2)

/-- The middle of the edge of a lift with an ordering. -/
def middle (x : T.Lift S × {π : Equiv.Perm (Fin 4) // Equiv.Perm.sign π = 1}) : UpperHalfSpace :=
  x.1.map (puncturedMiddle (x.2.1 0) (x.2.1 1) (x.2.1.injective.ne (by decide)))

/-- Turning keeps the middle of the edge. -/
theorem middle_turnLift (h : T.IsOrientedIdeal)
    (x : T.Lift S × {π : Equiv.Perm (Fin 4) // Equiv.Perm.sign π = 1}) :
    middle (turnLift h x) = middle x := by
  refine (isGlued_neighbourLift x.1 (x.2.1 2)).2 _ _ ?_ ?_
  · simp [puncturedMiddle, x.2.1.injective.eq_iff]
  · show _ = (renamePunctured (T.gluingPerm x.1.tet (x.2.1 2)).symm
      (puncturedMiddle (x.2.1 0) (x.2.1 1) (x.2.1.injective.ne (by decide)))).1
    rw [renamePunctured_puncturedMiddle]
    simp [turnLift, nextWedge, show Equiv.swap (2 : Fin 4) 3 0 = 0 by decide,
      show Equiv.swap (2 : Fin 4) 3 1 = 1 by decide]

/-- Turning around a whole edge returns to the lift. -/
theorem iterate_turnLift_period (h : T.IsOrientedIdeal) (L : T.Lift S)
    (π : {π : Equiv.Perm (Fin 4) // Equiv.Perm.sign π = 1}) :
    ((turnLift h)^[wedgePeriod h (L.tet, π)] (L, π)).1 = L := by
  have key : ∀ n, (((turnLift h)^[n] (L, π)).1.tet, ((turnLift h)^[n] (L, π)).2) =
      (nextWedgePerm h ^ n) (L.tet, π) ∧ middle ((turnLift h)^[n] (L, π)) = middle (L, π) := by
    intro n
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
      rw [iterate_succ_apply', pow_succ', Equiv.Perm.mul_apply, middle_turnLift, ← ih.1]
      exact ⟨Prod.ext (isGlued_neighbourLift _ _).1 rfl, ih.2⟩
  obtain ⟨hw, hm⟩ := key (wedgePeriod h (L.tet, π))
  rw [pow_wedgePeriod] at hw
  obtain ⟨h1, h3⟩ := Prod.ext_iff.1 hw
  generalize (turnLift h)^[wedgePeriod h (L.tet, π)] (L, π) = x at h1 h3 hm ⊢
  obtain ⟨x, ρ⟩ := x
  obtain rfl : ρ = π := h3
  exact lift_ext h1 _ hm

variable (T S) in
/-- The lift system of lifts with ideal vertices, which differ in each lift and have shapes in the
closed upper half plane. -/
def liftSystem (h : T.IsOrientedIdeal) (hS : S.IsOriented)
    (v : T.Lift S → Fin 4 → OnePoint ℂ) (hv : ∀ L : T.Lift S, L.HasIdealVertices (v L))
    (hinj : ∀ L, Injective (v L))
    (him : ∀ L (π : Equiv.Perm (Fin 4)), Equiv.Perm.sign π = 1 →
      0 ≤ (edgeShape (v L ∘ π)).im) : LiftSystem T h where
  Lifted := T.Lift S
  tet := Lift.tet
  vert := v
  nb := neighbourLift
  exists_lift := exists_lift
  tet_nb L b := (isGlued_neighbourLift L b).1
  nb_nb := neighbourLift_neighbourLift
  vert_nb L b _ ha := vert_eq_of_isGlued hv (isGlued_neighbourLift L b) ha
  edgeShape_eq L L' ht π := by
    obtain ⟨g, hg⟩ := exists_smul_vert hv hS ht
    simp only [edgeShape, show v L' = fun a => Matrix.SpecialLinearGroup.toGL g • v L a from
      funext hg]
    exact (shapeParameter_smul g _).symm.trans (congrArg _ (funext fun i => by fin_cases i <;> rfl))
  injective_vert := hinj
  im_nonneg := him
  closing := iterate_turnLift_period h

end

end SpineCalculus

end
