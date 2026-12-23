/-
The double of a triangulated surface with full ends.
-/
import Canon.DefectTQFT.Orbifold.Proofs.Family.Gluing
import Canon.Lemmas.DefectTQFT.RTDefect.DualDrawing.Signs
import Canon.Bordism.Glue
import Canon.Bordism.Reverse
import Canon.Lemmas.Bordism.GluingMaps
import Canon.Lemmas.Bordism.TwoCollarUnique
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Triangulation.Purity
import Canon.Manifold.Orientation.ModelChange
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Fans
import Canon.Lemmas.Triangulation.SmoothImage

/-!
# Positive orderings in a triangulated surface with boundary

A surface out of the empty manifold glued to its reverse is a closed surface, and a triangulation
with a full end gives one of the double, whose positive orderings restrict to those of the
surface.  So the facts on the two sides of an edge and on the star of a vertex of a closed
surface pass to the surface with boundary.

## Main definitions

* `TuraevViro.Surfaces.positive A`: the positive orderings of the triangles.

## Main results

* `TuraevViro.Surfaces.exists_mem_of_edge`: an edge off the end has a positive triangle on every
  side.
* `TuraevViro.Surfaces.isFree_or_of_end`: an edge of the end is free in one direction.
* `TuraevViro.Surfaces.joined`: the triangles at a vertex are joined across edges.
-/

open DefectTQFT DefectTQFT.RTDefect BordismB AbstractSimplicialComplex Set
open scoped Manifold ContDiff

noncomputable section

namespace TuraevViro.Surfaces

variable {M₀ N : BordismB.ClosedOrientedManifold 1} [IsEmpty M₀.carrier] {S : BordismB M₀ N}
  {T₀ : TriangulationB M₀.carrier} {T₁ : TriangulationB N.carrier}
  (A : FullEndsTriangulation S T₀ T₁)

/-- The positive orderings of the triangles. -/
abbrev positive : Set (Fin 3 → Fin A.T.numVertices) :=
  {s | A.T.IsPositiveOrdering S.orientation s}

/-- The triangulation read as one of the reversed surface. -/
def reverseEnds : FullEndsTriangulation S.reverse T₁ T₀ where
  T := A.T
  isOfClass := A.isOfClass
  ι₀ := A.ι₁
  ι₁ := A.ι₀
  strictMono₀ := A.strictMono₁
  strictMono₁ := A.strictMono₀
  mem_iff₀ := A.mem_iff₁
  mem_iff₁ := A.mem_iff₀
  ne a b h := A.ne b a h.symm
  notMem a b h := A.notMem b a (Finset.pair_comm (A.ι₁ a) (A.ι₀ b) ▸ h)
  apply₀ := A.apply₁
  apply₁ := A.apply₀

/-- The affine parametrisation of an open triangle is of class `C¹`. -/
theorem contMDiff_affine {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I 1 X] {T : TriangulationB X} (hT : T.IsOfClass I 1)
    {v : Fin 3 → Fin T.numVertices} (hs : Finset.univ.image v ∈ T.faces) :
    ContMDiff (𝓡 2) I 1 fun t : TriangulationB.openSimplex 2 =>
      T.toHomeomorph ⟨stdSimplex.map v (TriangulationB.barycentric t),
        T.complex.map_mem_realization v hs (fun j => Finset.mem_image_of_mem v (Finset.mem_univ j))
          (TriangulationB.barycentric t)⟩ := by
  classical
  obtain ⟨g, hg, hgc, -⟩ := hT.2 _ hs
  let B : EuclideanSpace ℝ (Fin 2) → (Fin T.numVertices → ℝ) := fun u =>
    FunOnFinite.linearMap ℝ ℝ v (Fin.cons (1 - ∑ l, u l) fun l => u l)
  have hB : ContMDiff (𝓡 2) 𝓘(ℝ, Fin T.numVertices → ℝ) 1 B := by
    refine ContDiff.contMDiff (contDiff_pi.2 fun i => ?_)
    simp only [B, FunOnFinite.linearMap_apply_apply]
    refine ContDiff.sum fun j _ => ?_
    refine Fin.cases ?_ (fun l => ?_) j
    · simp only [Fin.cons_zero]
      exact contDiff_const.sub (ContDiff.sum fun l _ => contDiff_piLp_apply 2 (i := l))
    · simp only [Fin.cons_succ]
      exact contDiff_piLp_apply 2 (i := l)
  have hface : ∀ t : TriangulationB.openSimplex 2,
      (stdSimplex.map v (TriangulationB.barycentric t) : Fin T.numVertices → ℝ) ∈
        closedFace (Finset.univ.image v) :=
    fun t => map_mem_closedFace v (fun j => Finset.mem_image_of_mem v (Finset.mem_univ j)) _
  refine (ContMDiffOn.comp_contMDiff (hgc) (hB.comp (contMDiff_subtype_val (n := 1)))
    fun t => hface t).congr fun t => ?_
  exact (hg ⟨_, T.complex.map_mem_realization v hs
    (fun j => Finset.mem_image_of_mem v (Finset.mem_univ j)) (TriangulationB.barycentric t)⟩
      (hface t)).symm

/-- The double of a triangulated surface: a triangulated closed surface which the surface covers
twice, matching positive orderings on the first copy. -/
theorem exists_double :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CompactSpace X)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) X) (_ : IsManifold (𝓡 2) ∞ X)
      (_ : IsManifold (𝓡 2) 1 X)
      (o : Manifold.Orientation (𝓡 2) X) (C : TriangulationB X)
      (g₁ g₂ : Fin A.T.numVertices → Fin C.numVertices),
      C.IsOfClass (𝓡 2) 1 ∧ Function.Injective g₁ ∧ Function.Injective g₂ ∧
      (∀ v, v ∈ range g₁ ∨ v ∈ range g₂) ∧
      (∀ a b, g₁ a = g₂ b → a = b ∧ a ∈ range A.ι₁) ∧ (∀ u, g₁ (A.ι₁ u) = g₂ (A.ι₁ u)) ∧
      (∀ s, s.image g₁ ∈ C.faces ↔ s ∈ A.T.faces) ∧ (∀ s ∈ A.T.faces, s.image g₂ ∈ C.faces) ∧
      (∀ s ∈ C.faces, (∃ t ∈ A.T.faces, t.image g₁ = s) ∨ ∃ t ∈ A.T.faces, t.image g₂ = s) ∧
      ∀ v : Fin 3 → Fin A.T.numVertices,
        C.IsPositiveOrdering o (g₁ ∘ v) ↔ A.T.IsPositiveOrdering S.orientation v := by
  classical
  obtain ⟨W, j₁, j₂, hG⟩ := exists_isGluing S S.reverse
  obtain ⟨T, g₁, g₂, hA, -, -⟩ := FullEndsTriangulation.exists_gluing hG A (reverseEnds A)
  have : BoundarylessManifold (𝓡∂ 2) W.carrier :=
    ModelWithCorners.Boundaryless.iff_boundary_eq_empty.1 (boundary_eq_empty_of_isEmpty W)
  let X := Manifold.OverEuclidean 2 W.carrier
  let D := Manifold.OverEuclidean.diffeomorph 2 W.carrier ∞
  let o : Manifold.Orientation (𝓡 2) X := Manifold.OverEuclidean.orientation 2 W.orientation
  let C : TriangulationB X := { T.T with toHomeomorph := T.T.toHomeomorph.trans D.toHomeomorph }
  have hC : C.IsOfClass (𝓡 2) 1 := T.isOfClass.map_diffeomorph D
  let j : S.carrier → X := fun x => D (j₁ x)
  have hj : ContMDiff (𝓡∂ 2) (𝓡 2) 1 j :=
    (D.contMDiff.comp hG.contMDiff_left).of_le (by simp)
  have hbij : ∀ x, Function.Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) j₁ x) := fun x => by
    let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) j₁ x).toLinearMap
    exact ⟨hG.injective_mfderiv_left x,
      (LinearMap.injective_iff_surjective (f := L)).1 (hG.injective_mfderiv_left x)⟩
  have hpres : ∀ x, S.orientation.PreservesAt o j x := fun x => by
    refine (Manifold.ModelChange.preservesAt_equiv_comp_iff
      (Manifold.contMDiffOn_halfSpaceInterior 2 1) (Manifold.contMDiffOn_halfSpaceInterior_symm 2 1)
      (hG.contMDiff_left.mdifferentiableAt (by simp))).2 ?_
    refine Manifold.Orientation.preservesAt_of_mem_closure
      (hG.contMDiff_left.contMDiffAt.of_le (by simp)) (hbij x) ?_
    refine closure_mono (fun y hy => hG.preservesAt_left y fun hyb => ?_)
      ((𝓡∂ 2).dense_interior (M := S.carrier) x)
    have hb : y ∈ (𝓡∂ 2).boundary S.carrier := S.boundary_eq ▸ Or.inr hyb
    exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint y).1 hy hb
  have hinter : ∀ a b, g₁ a = g₂ b → a = b ∧ a ∈ range A.ι₁ := fun a b h => by
    obtain ⟨u, ha, hb⟩ := hA.inter a b h
    exact ⟨ha.symm.trans hb, u, ha⟩
  have hiff : ∀ s, s.image g₁ ∈ C.faces ↔ s ∈ A.T.faces := fun s => by
    refine ⟨fun hs => ?_, hA.mem₀ s⟩
    rcases hA.exists_mem _ hs with ⟨t, ht, he⟩ | ⟨t, ht, he⟩
    · exact Finset.image_injective hA.strictMono₀.injective he ▸ ht
    · suffices s = t from this ▸ ht
      ext x
      constructor
      · intro hx
        obtain ⟨y, hy, hy'⟩ := Finset.mem_image.1 (he.symm ▸ Finset.mem_image_of_mem g₁ hx)
        exact (hinter x y hy'.symm).1 ▸ hy
      · intro hx
        obtain ⟨y, hy, hy'⟩ := Finset.mem_image.1 (he ▸ Finset.mem_image_of_mem g₂ hx)
        exact (hinter y x hy').1 ▸ hy
  refine ⟨X, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, o, C, g₁, g₂, hC, hA.strictMono₀.injective, hA.strictMono₁.injective, hA.cover,
    hinter, hA.comm, hiff, hA.mem₁, hA.exists_mem, fun v => ?_⟩
  have himg : Finset.univ.image (g₁ ∘ v) = (Finset.univ.image v).image g₁ :=
    Finset.image_image.symm
  have key : ∀ (hs : Finset.univ.image v ∈ A.T.faces)
      (hs' : Finset.univ.image (g₁ ∘ v) ∈ C.faces) (t : TriangulationB.openSimplex 2),
      C.toHomeomorph ⟨stdSimplex.map (g₁ ∘ v) (TriangulationB.barycentric t),
        C.complex.map_mem_realization (g₁ ∘ v) hs'
          (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)) _⟩ =
        j (A.T.toHomeomorph ⟨stdSimplex.map v (TriangulationB.barycentric t),
          A.T.complex.map_mem_realization v hs
            (fun i => Finset.mem_image_of_mem v (Finset.mem_univ i)) _⟩) := fun hs hs' t => by
    refine congrArg D (hA.apply₀ _ ⟨stdSimplex.map (g₁ ∘ v) (TriangulationB.barycentric t),
      C.complex.map_mem_realization (g₁ ∘ v) hs'
        (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)) _⟩ fun a => ?_)
    simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    refine Finset.sum_congr (Finset.filter_congr fun i _ => ?_) fun _ _ => rfl
    exact hA.strictMono₀.injective.eq_iff
  constructor
  · rintro ⟨hinj, hs', F, hF, hp⟩
    have hs : Finset.univ.image v ∈ A.T.faces := (hiff _).1 (himg ▸ hs')
    refine ⟨hinj.of_comp, hs, _, fun t => rfl, fun t => ?_⟩
    have hFe : F = j ∘ fun t => A.T.toHomeomorph
        ⟨stdSimplex.map v (TriangulationB.barycentric t), A.T.complex.map_mem_realization v hs
          (fun i => Finset.mem_image_of_mem v (Finset.mem_univ i)) _⟩ :=
      funext fun t => (hF t).trans (key hs hs' t)
    have hd := (contMDiff_affine A.isOfClass hs t).mdifferentiableAt one_ne_zero
    rcases Manifold.Orientation.preservesAt_or_neg _ S.orientation (x := t)
      (f := fun t => A.T.toHomeomorph ⟨stdSimplex.map v (TriangulationB.barycentric t),
        A.T.complex.map_mem_realization v hs
          (fun i => Finset.mem_image_of_mem v (Finset.mem_univ i)) _⟩) (by
      obtain ⟨B, hB, -⟩ := hp t
      have hB' : Function.Injective (mfderiv (𝓡 2) (𝓡 2) F t) := by
        rw [show (mfderiv (𝓡 2) (𝓡 2) F t : _ → _) = B from funext fun w => (hB w).symm]
        exact B.injective
      rw [hFe, mfderiv_comp t (hj.mdifferentiableAt one_ne_zero) hd] at hB'
      let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
        (mfderiv (𝓡 2) (𝓡∂ 2) (fun t => A.T.toHomeomorph
          ⟨stdSimplex.map v (TriangulationB.barycentric t), A.T.complex.map_mem_realization v hs
            (fun i => Finset.mem_image_of_mem v (Finset.mem_univ i)) _⟩) t).toLinearMap
      have hL : Function.Injective L := fun a b h => hB'
        (congrArg (mfderiv (𝓡∂ 2) (𝓡 2) j _) h)
      exact ⟨hL, (LinearMap.injective_iff_surjective (f := L)).1 hL⟩) with h | h
    · exact h
    · refine absurd ?_ (hp t).not_neg
      rw [hFe]
      exact ((Manifold.Orientation.preservesAt_neg_neg_iff).2 (hpres _)).comp h
        (hj.mdifferentiableAt one_ne_zero) hd
  · rintro ⟨hinj, hs, F, hF, hp⟩
    have hs' : Finset.univ.image (g₁ ∘ v) ∈ C.faces := himg ▸ (hiff _).2 hs
    refine ⟨hA.strictMono₀.injective.comp hinj, hs', j ∘ F,
      fun t => (congrArg j (hF t)).trans (key hs hs' t).symm, fun t => ?_⟩
    refine (hpres _).comp (hp t) (hj.mdifferentiableAt one_ne_zero) ?_
    rw [show F = _ from funext hF]
    exact (contMDiff_affine A.isOfClass hs t).mdifferentiableAt one_ne_zero

/-- Positivity for the orientation is the sign one. -/
theorem hasSimplexSign_one_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I 1 X] {T : TriangulationB X} {o : Manifold.Orientation I X}
    {d : ℕ} {a : Fin (d + 1) → Fin T.numVertices} :
    HasSimplexSign T o a 1 ↔ T.IsPositiveOrdering o a := by
  rw [HasSimplexSign, if_pos rfl]

omit [IsEmpty M₀.carrier] in
/-- A positive ordering lists a triangle. -/
theorem triangle_of_positive {a b c : Fin A.T.numVertices} (h : ![a, b, c] ∈ positive A) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ {a, b, c} ∈ A.T.faces :=
  ⟨fun e => absurd (h.1 (a₁ := 0) (a₂ := 1) e) (by decide),
    fun e => absurd (h.1 (a₁ := 0) (a₂ := 2) e) (by decide),
    fun e => absurd (h.1 (a₁ := 1) (a₂ := 2) e) (by decide),
    image_vecCons_three a b c ▸ h.2.1⟩

/-- A map applied to a listing. -/
theorem comp_vecCons {α β : Type*} (g : α → β) (a b c : α) :
    g ∘ ![a, b, c] = ![g a, g b, g c] :=
  funext fun i => by fin_cases i <;> rfl

/-- The positive orderings of a triangle are cyclic shifts of one. -/
theorem positive_triangle {a b c : Fin A.T.numVertices} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hf : {a, b, c} ∈ A.T.faces) :
    (![a, b, c] ∈ positive A ∨ ![a, c, b] ∈ positive A) ∧
      (![a, b, c] ∈ positive A → ![b, c, a] ∈ positive A ∧ ![a, c, b] ∉ positive A) := by
  obtain ⟨X, _, _, _, _, _, _, o, C, g₁, g₂, hC, hg₁, -, -, -, -, hiff, -, -, hpos⟩ :=
    exists_double A
  have ht : C.IsTriangle (g₁ a) (g₁ b) (g₁ c) := ⟨hg₁.ne hab, hg₁.ne hac, hg₁.ne hbc, by
    simpa [Finset.image_insert] using (hiff _).2 hf⟩
  have hp : ∀ x y z, ![x, y, z] ∈ positive A ↔ HasSimplexSign C o ![g₁ x, g₁ y, g₁ z] 1 :=
    fun x y z => by
      rw [hasSimplexSign_one_iff, ← comp_vecCons]
      exact (hpos _).symm
  refine ⟨?_, fun h => ⟨(hp b c a).2 (((hp a b c).1 h).rotate hC ht), fun h' => ?_⟩⟩
  · obtain ⟨ε, hε⟩ := exists_hasSimplexSign hC ht (o := o)
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact Or.inl ((hp _ _ _).2 hε)
    · exact Or.inr ((hp _ _ _).2 (by simpa using hε.swap))
  · exact absurd (hasSimplexSign_inj hC ht ((hp a b c).1 h) ((hp a c b).1 h').swap) (by decide)

/-- There is one positive triangle at most on a side of an edge. -/
theorem positive_unique {a b c c' : Fin A.T.numVertices} (h : ![a, b, c] ∈ positive A)
    (h' : ![a, b, c'] ∈ positive A) : c = c' := by
  obtain ⟨X, _, _, _, _, _, _, o, C, g₁, g₂, hC, hg₁, -, -, -, -, hiff, -, -, hpos⟩ :=
    exists_double A
  have hp : ∀ {z}, ![a, b, z] ∈ positive A →
      C.IsTriangle (g₁ a) (g₁ b) (g₁ z) ∧ HasSimplexSign C o ![g₁ a, g₁ b, g₁ z] 1 :=
    fun {z} hz => by
    obtain ⟨hab, haz, hbz, hf⟩ := triangle_of_positive A hz
    refine ⟨⟨hg₁.ne hab, hg₁.ne haz, hg₁.ne hbz,
      by simpa [Finset.image_insert] using (hiff _).2 hf⟩, ?_⟩
    rw [hasSimplexSign_one_iff, ← comp_vecCons]
    exact (hpos _).2 hz
  by_contra hne
  exact absurd (hasSimplexSign_inj hC (hp h').1 (hp h').2
    ((hp h).2.opposite hC (hp h).1 (hp h').1 (hg₁.ne hne))) (by decide)

/-- An edge off the end has a positive triangle to its left. -/
theorem exists_mem_of_edge {a b : Fin A.T.numVertices} (hab : a ≠ b)
    (he : {a, b} ∈ A.T.faces) (hend : ¬(a ∈ range A.ι₁ ∧ b ∈ range A.ι₁)) :
    ∃ c, ![a, b, c] ∈ positive A := by
  obtain ⟨X, _, _, _, _, _, _, o, C, g₁, g₂, hC, hg₁, -, -, hinter, -, hiff, -, hmem, hpos⟩ :=
    exists_double A
  obtain ⟨k, -, -, hk, -, hsk, -, -⟩ := exists_tail_head hC (o := o) (hg₁.ne hab)
    (by simpa [Finset.image_insert] using (hiff _).2 he)
  obtain ⟨c, rfl⟩ : k ∈ range g₁ := by
    rcases hmem _ hk.mem with ⟨t, -, ht⟩ | ⟨t, -, ht⟩
    · obtain ⟨c, -, hc⟩ := Finset.mem_image.1 (ht.symm ▸
        (by simp : k ∈ ({g₁ a, g₁ b, k} : Finset _)))
      exact ⟨c, hc⟩
    · have hr : ∀ x : Fin A.T.numVertices, g₁ x ∈ t.image g₂ → x ∈ range A.ι₁ := fun x hx => by
        obtain ⟨y, -, hy⟩ := Finset.mem_image.1 hx
        exact (hinter x y hy.symm).2
      exact absurd ⟨hr a (ht ▸ by simp), hr b (ht ▸ by simp)⟩ hend
  refine ⟨c, ?_⟩
  rw [hasSimplexSign_one_iff, ← comp_vecCons] at hsk
  exact (hpos _).1 hsk

/-- An edge of the end is free in one direction. -/
theorem isFree_or_of_end {u x : Fin T₁.numVertices} (hux : u ≠ x)
    (d : A.T.complex.toPreAbstractSimplicialComplex.Dart) (hd : d.1 = (A.ι₁ u, A.ι₁ x)) :
    IsFree (positive A) d ∨ IsFree (positive A) d.swap := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨c, hc⟩ := Classical.not_forall_not.1 hcon.1
  obtain ⟨c', hc'⟩ := Classical.not_forall_not.1 hcon.2
  simp only [PreAbstractSimplicialComplex.Dart.swap, hd] at hc hc'
  obtain ⟨X, _, _, _, _, _, _, o, C, g₁, g₂, hC, hg₁, hg₂, -, hinter, hcomm, hiff, hmem₂, -, -⟩ :=
    exists_double A
  obtain ⟨h1, h2, h3, hf⟩ := triangle_of_positive A hc
  obtain ⟨-, h2', h3', hf'⟩ := triangle_of_positive A hc'
  have hcc : c ≠ c' := fun e => by
    subst e
    have hr := ((positive_triangle A h1.symm h2' h3' hf').2 hc').2
    exact hr (((positive_triangle A h1 h2 h3 hf).2 hc).1)
  -- neither third vertex is on the end
  have hout : ∀ z, {A.ι₁ u, A.ι₁ x, z} ∈ A.T.faces → A.ι₁ u ≠ z → A.ι₁ x ≠ z →
      z ∉ range A.ι₁ := by
    rintro _ hz hne hne' ⟨y, rfl⟩
    have hT : ({u, x, y} : Finset _) ∈ T₁.faces := (A.mem_iff₁ _).1 (by simpa using hz)
    have h3 := T₁.card_le_of_chartedSpace (n := 1) hT
    rw [Finset.card_eq_three.2 ⟨u, x, y, hux, fun e => hne (congrArg _ e),
      fun e => hne' (congrArg _ e), rfl⟩] at h3
    omega
  have hf'' : {A.ι₁ u, A.ι₁ x, c'} ∈ A.T.faces := Finset.insert_comm (A.ι₁ x) (A.ι₁ u) {c'} ▸ hf'
  have ht : C.IsTriangle (g₁ (A.ι₁ u)) (g₁ (A.ι₁ x)) (g₁ c) :=
    ⟨hg₁.ne h1, hg₁.ne h2, hg₁.ne h3, by simpa [Finset.image_insert] using (hiff _).2 hf⟩
  have ht' : C.IsTriangle (g₁ (A.ι₁ u)) (g₁ (A.ι₁ x)) (g₁ c') :=
    ⟨hg₁.ne h1, hg₁.ne h3', hg₁.ne h2', by simpa [Finset.image_insert] using (hiff _).2 hf''⟩
  have hmem : {g₁ (A.ι₁ u), g₁ (A.ι₁ x), g₂ c} ∈ C.faces := by
    rw [hcomm u, hcomm x]
    simpa [Finset.image_insert] using hmem₂ _ hf
  have hnr := hout c hf h2 h3
  have ht'' : C.IsTriangle (g₁ (A.ι₁ u)) (g₁ (A.ι₁ x)) (g₂ c) :=
    ⟨hg₁.ne h1, fun e => h2 (hinter _ _ e).1, fun e => h3 (hinter _ _ e).1, hmem⟩
  rcases TriangulationB.eq_or_eq_of_isTriangle ht ht' (hg₁.ne hcc) ht'' with e | e
  · exact hnr (hinter _ _ e.symm).2
  · exact hout c' hf'' h3' h2' (hinter _ _ e.symm).2

/-- The triangles at a vertex are joined across edges. -/
theorem joined (w : Fin A.T.numVertices) (F : Finset (Fin A.T.numVertices) → Prop)
    (hF : ∀ u a b, u ≠ w → a ≠ u → a ≠ w → b ≠ u → b ≠ w → {a, u, w} ∈ A.T.faces →
      {b, u, w} ∈ A.T.faces → (F {a, u, w} ↔ F {b, u, w}))
    {s t : Finset (Fin A.T.numVertices)} (hs : s ∈ A.T.faces) (ht : t ∈ A.T.faces)
    (hs3 : s.card = 3) (ht3 : t.card = 3) (hws : w ∈ s) (hwt : w ∈ t) (h : F s) : F t := by
  classical
  obtain ⟨X, _, _, _, _, _, _, o, C, g₁, g₂, hC, hg₁, hg₂, hcov, hinter, hcomm, hiff, -, hmem, -⟩ :=
    exists_double A
  let π : Fin C.numVertices → Fin A.T.numVertices := fun v =>
    if hv : v ∈ range g₁ then hv.choose else ((hcov v).resolve_left hv).choose
  have hπ₁ : ∀ a, π (g₁ a) = a := fun a => by
    simp only [π, dif_pos (mem_range_self (f := g₁) a)]
    exact hg₁ (mem_range_self (f := g₁) a).choose_spec
  have hπ₂ : ∀ b, π (g₂ b) = b := fun b => by
    by_cases hv : g₂ b ∈ range g₁
    · obtain ⟨a, ha⟩ := hv
      rw [← ha, hπ₁]
      exact (hinter a b ha).1
    · simp only [π, dif_neg hv]
      exact hg₂ ((hcov (g₂ b)).resolve_left hv).choose_spec
  have hface : ∀ r ∈ C.faces, r.image π ∈ A.T.faces ∧ InjOn π r := fun r hr => by
    rcases hmem r hr with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    all_goals
      refine ⟨by simp [Finset.image_image, Function.comp_def, hπ₁, hπ₂, hq], ?_⟩
      intro x hx y hy hxy
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hy
      simp only [hπ₁, hπ₂] at hxy
      rw [hxy]
  have hcard : ∀ q : Finset (Fin A.T.numVertices), q.card = 3 → (q.image g₁).card = 3 :=
    fun q hq => (Finset.card_image_of_injective q hg₁).trans hq
  have key := C.eq_of_forall_edge_eq (g₁ w) (fun r => F (r.image π))
    (fun v hv a b ha hav haw hb hbv hbw => propext ?_)
    ((hiff s).2 hs) (hcard s hs3) (Finset.mem_image_of_mem g₁ hws)
    ((hiff t).2 ht) (hcard t ht3) (Finset.mem_image_of_mem g₁ hwt)
  · have hid : ∀ q : Finset (Fin A.T.numVertices), (q.image g₁).image π = q := fun q => by
      simp [Finset.image_image, Function.comp_def, hπ₁]
    simp only [hid] at key
    exact key ▸ h
  · obtain ⟨hfa, hia⟩ := hface _ ha
    obtain ⟨hfb, hib⟩ := hface _ hb
    have hne : ∀ {r : Finset (Fin C.numVertices)}, InjOn π r → ∀ x ∈ r, ∀ y ∈ r,
        x ≠ y → π x ≠ π y :=
      fun hi x hx y hy hxy e => hxy (hi hx hy e)
    simp only [Finset.image_insert, Finset.image_singleton, hπ₁] at hfa hfb ⊢
    refine hF _ _ _ ?_ ?_ ?_ ?_ ?_ hfa hfb
    · simpa only [hπ₁] using hne hia v (by simp) (g₁ w) (by simp) hv
    · exact hne hia a (by simp) v (by simp) hav
    · simpa only [hπ₁] using hne hia a (by simp) (g₁ w) (by simp) haw
    · exact hne hib b (by simp) v (by simp) hbv
    · simpa only [hπ₁] using hne hib b (by simp) (g₁ w) (by simp) hbw

end TuraevViro.Surfaces

end
