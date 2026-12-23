import Canon.TangleGeneral.Higher.Proofs.Birth.ChainRestrict
import Canon.TangleGeneral.Higher.Proofs.Birth.InnerIntervals
import Canon.TangleGeneral.Higher.Proofs.Birth.SqueezeKeep
import Canon.TangleGeneral.Higher.Proofs.Morse.Squeeze.Trim

/-!
# Cutting tangles down to the inner intervals

Each interval of the last time moves inwards by up to one eighth of its length at both ends.  The
cuts stay submersive, so any tangle is cut down to the moving boxes, naturally and starting at
itself; horizontal points, lying in no interval, stay, so the new points are kept.  At the end are
the inner intervals, over which the fold of a tangle has a smooth profile.

## Main definitions

* `TangleGeneral.Higher.innerRamp I w`: the moving intervals.
* `TangleGeneral.Higher.innerCut`, `innerMap`, `innerStage`: tangles cut down to them.

## Main results

* `TangleGeneral.Higher.innerRamp_one`: they end at the inner intervals.
* `TangleGeneral.Higher.innerCut_spatial`, `innerCut_zero`: naturality and the start.
* `TangleGeneral.Higher.isPoint_innerCut_iff`: the new points are kept.
-/

open CategoryTheory Opposite Set HigherBord HigherTangle
open TangleGeneral.Labels (LabelledSimplex Labelled pathStart)
open TangleGeneral.Continuous

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n l m : ℕ} {K : Fin (k + (n + 1)) → ℕ}

/-- The share of its length to which an interval shrinks about its middle: from one half down by
one eighth, as the values at the vertices go from zero to one. -/
def innerRate (w : Fin (l + 1) → ℝ) (s : ExtSimplex l) : ℝ :=
  1 / 2 - Real.smoothTransition (ExtSimplex.affine w s) * (1 / 8)

/-- The share is smooth. -/
theorem isSmooth_innerRate (w : Fin (l + 1) → ℝ) : ExtSimplex.IsSmooth (innerRate w) :=
  (ExtSimplex.isSmooth_const _).sub (((ExtSimplex.isSmooth_affine w).comp_contDiff
    Real.smoothTransition.contDiff).mul (ExtSimplex.isSmooth_const _))

/-- It is positive and at most one half. -/
theorem innerRate_mem (w : Fin (l + 1) → ℝ) (s : ExtSimplex l) :
    0 < innerRate w s ∧ innerRate w s ≤ 1 / 2 := by
  have h₀ := Real.smoothTransition.nonneg (ExtSimplex.affine w s)
  have h₁ := Real.smoothTransition.le_one (ExtSimplex.affine w s)
  constructor <;> unfold innerRate <;> linarith

/-- **The intervals with those of the last time moved inwards.** -/
def innerRamp (I : ∀ i, IntSimplex (K i) l) (w : Fin (l + 1) → ℝ) : ∀ i, IntSimplex (K i) l :=
  Function.update I (Fin.last (k + n)) (trimTimes I (innerRate w) (isSmooth_innerRate w)
    (fun s ↦ (innerRate_mem w s).1) (fun s ↦ (innerRate_mem w s).2) (Fin.last (k + n)))

variable (I : ∀ i, IntSimplex (K i) l)

/-- The other intervals are the given ones. -/
theorem innerRamp_of_ne (w : Fin (l + 1) → ℝ) {i : Fin (k + (n + 1))}
    (h : i ≠ Fin.last (k + n)) : innerRamp I w i = I i :=
  Function.update_of_ne h _ _

/-- **With the values one they are the inner intervals.** -/
theorem innerRamp_one : innerRamp I (fun _ ↦ 1) = innerIntervals I := by
  have e : ∀ s, innerRate (fun _ : Fin (l + 1) ↦ (1 : ℝ)) s = 3 / 8 := fun s ↦ by
    rw [innerRate, ExtSimplex.affine_one, Real.smoothTransition.one]
    norm_num
  refine congrArg (Function.update I (Fin.last (k + n))) ?_
  ext j s <;> simp only [trimTimes_a, trimTimes_b, e, innerTimes] <;> ring

/-- The moving intervals lie in the given ones. -/
theorem innerRamp_mem (w : Fin (l + 1) → ℝ) (i : Fin (k + (n + 1))) (j : Fin (K i + 1))
    (s : ExtSimplex l) :
    (I i).a j s ≤ (innerRamp I w i).a j s ∧ (innerRamp I w i).b j s ≤ (I i).b j s := by
  rcases eq_or_ne i (Fin.last (k + n)) with rfl | h
  · rw [innerRamp, Function.update_self]
    exact ⟨(trimTimes_mem_Icc I _ _ _ _ _ j s).1.1, (trimTimes_mem_Icc I _ _ _ _ _ j s).2.2⟩
  · rw [innerRamp_of_ne I w h]
    exact ⟨le_rfl, le_rfl⟩

/-- The moving boxes lie in the given ones. -/
theorem boxFamily_innerRamp_subset (w : Fin (l + 1) → ℝ) :
    boxFamily (innerRamp I w) ⊆ boxFamily I := fun q hq i ↦
  ⟨(innerRamp_mem I w i 0 q.2).1.trans_lt (hq i).1,
    (hq i).2.trans_le (innerRamp_mem I w i _ q.2).2⟩

/-- With the values zero nothing moves. -/
theorem innerRamp_zero : innerRamp I (fun _ ↦ 0) = I := by
  rw [innerRamp, trimTimes_of_forall_eq_half]
  · exact Function.update_eq_self _ _
  · intro s
    simp [innerRate, ExtSimplex.affine_zero]

/-- **The moving intervals commute with maps of vertices.** -/
theorem innerRamp_spatial (w : Fin (l + 1) → ℝ) (f : Fin (m + 1) → Fin (l + 1)) :
    (fun i ↦ (innerRamp I w i).spatial f) = innerRamp (fun i ↦ (I i).spatial f) (w ∘ f) := by
  funext i
  rcases eq_or_ne i (Fin.last (k + n)) with rfl | h
  · simp only [innerRamp, Function.update_self]
    ext j s <;>
      simp [trimTimes, innerRate, ExtSimplex.affine_map]
  · rw [innerRamp_of_ne I w h, innerRamp_of_ne _ _ h]

section Labelled

variable {P : Type} [TopologicalSpace P]
  {a : C(P, RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))))}
  (σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) a K l) (w : Fin (l + 1) → ℝ)

/-- **A tangle cut down to the moving intervals.** -/
def innerCut : LabelledSimplex (r := 0) (e := k) (n := n + 1) a K l :=
  σ.cutDown (innerRamp σ.I w) (boxFamily_innerRamp_subset σ.I w) fun i j x hx _ h₁ h₂ ↦
    σ.cut_submersive i j x hx ((innerRamp_mem σ.I w i j x.2.2).1.trans h₁)
      (h₂.trans (innerRamp_mem σ.I w i j x.2.2).2)

/-- With the values zero nothing changes. -/
theorem innerCut_zero : innerCut σ (fun _ ↦ 0) = σ := by
  refine LabelledSimplex.ext_label (PBordSimplex.ext (innerRamp_zero σ.I) ?_) fun _ _ _ ↦ rfl
  show σ.M ∩ Prod.snd ⁻¹' boxFamily (innerRamp σ.I fun _ ↦ 0) = σ.M
  rw [innerRamp_zero]
  exact inter_eq_left.2 fun x hx ↦ σ.subset_box x hx

/-- **It commutes with maps of vertices.** -/
theorem innerCut_spatial (f : Fin (m + 1) → Fin (l + 1)) :
    (innerCut σ w).spatial f = innerCut (σ.spatial f) (w ∘ f) := by
  refine LabelledSimplex.ext_label (PBordSimplex.ext (innerRamp_spatial σ.I w f) ?_)
    fun _ _ _ ↦ rfl
  show Total.map f ⁻¹' (σ.M ∩ Prod.snd ⁻¹' boxFamily (innerRamp σ.I w)) = _ ∩ _
  rw [show innerRamp (σ.spatial f).I (w ∘ f) = _ from (innerRamp_spatial σ.I w f).symm]
  rfl

variable {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  (Z : ((Labelled (r := 0) (e := k) (n := n + 1) a).obj d).Subcomplex)

/-- The map cutting a part down to the inner intervals. -/
def innerMap : (Z : SSet) ⟶ (Labelled (r := 0) (e := k) (n := n + 1) a).obj d where
  app _ := ↾fun z ↦ innerCut
    (z.1 : LabelledSimplex (r := 0) (e := k) (n := n + 1) a _ _) fun _ ↦ 1
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun z ↦
    (innerCut_spatial (z.1 : LabelledSimplex (r := 0) (e := k) (n := n + 1) a _ _)
      (fun _ ↦ 1) f.unop.toOrderHom).symm

variable {Z} (S : SimplexData (Z : SSet))
  (hmem : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L),
    innerCut (z.1 : LabelledSimplex (r := 0) (e := k) (n := n + 1) a _ _) w ∈ Z.obj L)

/-- A tangle of the part, cut down. -/
def innerImage {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L) :
    (Z : SSet).obj L :=
  ⟨_, hmem w z⟩

/-- **The shrinking of the last time as a deformation** of data of a part which it keeps. -/
def innerStage : S.Stage where
  deform w D := S.choose (innerImage hmem w (S.toSimplex D))
  congr w D D' e := by
    rw [S.toSimplex_choose, S.toSimplex_choose]
    exact congrArg (innerImage hmem w) e
  natural f w D := by
    rw [S.toSimplex_choose, S.toSimplex_choose]
    refine Subtype.ext (Eq.trans ?_ (innerCut_spatial _ w f.unop.toOrderHom).symm)
    exact congrArg (fun z ↦ innerCut (z.1 : LabelledSimplex (r := 0) (e := k) (n := n + 1) a _ _)
      (w ∘ f.unop.toOrderHom)) (S.toSimplex_comap f D)

/-- Its values. -/
theorem toSimplex_innerStage {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (D : S.Data L) : (S.toSimplex ((innerStage S hmem).deform w D)).1 =
      innerCut ((S.toSimplex D).1 : LabelledSimplex (r := 0) (e := k) (n := n + 1) a _ _) w :=
  congrArg Subtype.val (S.toSimplex_choose (innerImage hmem w (S.toSimplex D)))

/-- It starts at the identity. -/
theorem toSimplex_innerStage_zero {L : SimplexCategoryᵒᵖ} (D : S.Data L) :
    S.toSimplex ((innerStage S hmem).deform (fun _ ↦ 0) D) = S.toSimplex D :=
  Subtype.ext ((toSimplex_innerStage S hmem _ D).trans (innerCut_zero _))

end Labelled

section Marked

variable {V X : Type} [TopologicalSpace V] [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
  (z : ((markedTangles π V).obj d).obj L) (w : Fin (L.unop.len + 1) → ℝ)

/-- Horizontal points are in the moving boxes. -/
theorem mem_boxFamily_innerRamp_of_isPoint {y : Fin (k + (n + 1)) → ℝ}
    {s : ExtSimplex L.unop.len}
    (hp : (horizontalMarking (pathStart (markProj π V))).IsPoint z y s) :
    (y, s) ∈ boxFamily (innerRamp (LabelledSimplex.toPBordSimplex z).I w) := by
  let σ : PBordSimplex 0 (n + 1) (k + n + 1) (fun i ↦ (d.unop i).len) L.unop.len :=
    LabelledSimplex.toPBordSimplex z
  intro i
  rcases eq_or_ne i (Fin.last (k + n)) with rfl | h
  · rw [innerRamp, Function.update_self]
    exact mem_boxFamily_trimTimes_of_horizontal σ (innerRate w) (isSmooth_innerRate w) _ _
      (x := ((0 : Fin 0 → ℝ), y, s)) hp.1 hp.2 (Fin.last (k + n))
  · rw [innerRamp_of_ne _ _ h]
    exact σ.subset_box ((0 : Fin 0 → ℝ), y, s) hp.1 i

/-- **The shrinking keeps the new points.** -/
theorem isPoint_innerCut_iff (G₀ : MarkCondition k (n + 1) V) (y : Fin (k + (n + 1)) → ℝ)
    (s : ExtSimplex L.unop.len) :
    (newMarking π G₀).IsPoint (K := d) (L := L)
        (innerCut (z : LabelledSimplex (r := 0) (pathStart (markProj π V))
          (fun i ↦ (d.unop i).len) L.unop.len) w) y s ↔
      (newMarking π G₀).IsPoint z y s :=
  isPoint_cutDown_iff z _ _ _ (fun _ _ ↦ mem_boxFamily_innerRamp_of_isPoint z w) y s

end Marked

end TangleGeneral.Higher
