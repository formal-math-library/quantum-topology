import Canon.TangleGeneral.Higher.Proofs.Cap.Squeeze
import Canon.TangleGeneral.Values.Proofs.ForcedUnits.IdleEdges

/-!
# Tangles without turns in one direction are idle

When a labelled tangle is submersive onto the coordinates from a direction on, the intervals of
this direction may be widened to their whole span along a straight path, the others kept, and then
the tangle is degenerate in that direction.  So in every class kept by cutting down to new
intervals it lies in the component of a degenerate one: as an edge of the plane of the last two
directions it is idle, though it need not be empty.

## Main definitions

* `TangleGeneral.Higher.wholeSpanInterval`, `widenInterval`: the whole span and the path to it.

## Main results

* `TangleGeneral.Higher.exists_π₀_mk_idle`
* `TangleGeneral.Higher.isIdleEdge_of_submersive`: **edges without turns are idle.**
-/

open CategoryTheory Simplicial Opposite Set HigherBord HigherTangle
open HigherCat hiding cellIndex
open HigherCat.Bridge (levelPoint)
open CobordismLow.DimensionTwo.DualPart (cellIndex)
open TangleGeneral.Labels (Labelled LabelledSimplex pathStart)
open TangleGeneral.Continuous (Plane)
open TangleGeneral.Values (plane planeIndex IsIdleEdge)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

section Intervals

variable {K l m : ℕ} (I : IntSimplex K l)

/-- The whole span in every place. -/
def wholeSpanInterval : IntSimplex K l where
  a _ s := I.a 0 s
  b _ s := I.b (Fin.last K) s
  smooth_a _ := I.smooth_a 0
  smooth_b _ := I.smooth_b _
  lt _ s := (I.lt 0 s).trans_le (I.b_mono _ _ (Fin.le_last _) s)
  a_mono _ _ _ _ := le_rfl
  b_mono _ _ _ _ := le_rfl

/-- The straight path to the whole span, at the rate of the smooth step of an affine function. -/
def widenInterval (w : Fin (l + 1) → ℝ) : IntSimplex K l where
  a j s := I.a j s + Real.smoothTransition (ExtSimplex.affine w s) * (I.a 0 s - I.a j s)
  b j s := I.b j s +
    Real.smoothTransition (ExtSimplex.affine w s) * (I.b (Fin.last K) s - I.b j s)
  smooth_a j := (I.smooth_a j).add (((ExtSimplex.isSmooth_affine w).comp_contDiff
    Real.smoothTransition.contDiff).mul ((I.smooth_a 0).sub (I.smooth_a j)))
  smooth_b j := (I.smooth_b j).add (((ExtSimplex.isSmooth_affine w).comp_contDiff
    Real.smoothTransition.contDiff).mul ((I.smooth_b _).sub (I.smooth_b j)))
  lt j s := by
    nlinarith [I.lt j s, I.a_mono 0 j (Fin.zero_le _) s, I.b_mono j _ (Fin.le_last _) s,
      Real.smoothTransition.nonneg (ExtSimplex.affine w s)]
  a_mono i j h s := by
    nlinarith [I.a_mono i j h s, Real.smoothTransition.le_one (ExtSimplex.affine w s)]
  b_mono i j h s := by
    nlinarith [I.b_mono i j h s, Real.smoothTransition.le_one (ExtSimplex.affine w s)]

/-- Widened intervals pull back. -/
theorem widenInterval_spatial (w : Fin (l + 1) → ℝ) (f : Fin (m + 1) → Fin (l + 1)) :
    (widenInterval I w).spatial f = widenInterval (I.spatial f) (w ∘ f) := by
  ext j s <;> simp [widenInterval, IntSimplex.spatial, ExtSimplex.affine_map]

/-- At the values zero nothing is widened. -/
theorem widenInterval_zero : widenInterval I (fun _ ↦ 0) = I := by
  ext j s <;> simp [widenInterval, ExtSimplex.affine_zero]

/-- At the values one the intervals are the whole span. -/
theorem widenInterval_one : widenInterval I (fun _ ↦ 1) = wholeSpanInterval I := by
  ext j s <;> simp [widenInterval, wholeSpanInterval, ExtSimplex.affine_one]

variable {d : ℕ} {k : Fin d → ℕ} (i₀ : Fin d) (J : ∀ i, IntSimplex (k i) l)

/-- The intervals of one direction widened, the others kept. -/
def widenAt (w : Fin (l + 1) → ℝ) : ∀ i, IntSimplex (k i) l :=
  Function.update J i₀ (widenInterval (J i₀) w)

/-- Widening keeps the boxes. -/
theorem boxFamily_widenAt (w : Fin (l + 1) → ℝ) : boxFamily (widenAt i₀ J w) = boxFamily J := by
  ext q
  refine forall_congr' fun i ↦ ?_
  rcases eq_or_ne i i₀ with rfl | hi
  · simp [widenAt, widenInterval]
  · rw [widenAt, Function.update_of_ne hi]

end Intervals

variable {r e n : ℕ} {P : Type} [TopologicalSpace P]
  {a : C(P, RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))))}

section Path

variable {k : Fin (e + n) → ℕ} (i₀ : Fin (e + n)) (σ : LabelledSimplex a k 0)
  (hz : ∀ x ∈ σ.M, IsSubmersiveOnAt (n + 0) (Total.toAmbient '' σ.M) (cutProj r (e + n) 0 i₀)
    (Submodule.prod ⊤ (simplexDirection 0)) x.toAmbient)

include hz in
/-- A tangle without turns is cut submersively at the widened intervals, pulled back. -/
theorem cut_submersive_widenAt {l : ℕ} (w : Fin (l + 1) → ℝ) (f : Fin (l + 1) → Fin 1) :
    ∀ i j, ∀ x ∈ (σ.spatial f).M, x.2 ∈ boxFamily (widenAt i₀ (σ.spatial f).I w) →
      (widenAt i₀ (σ.spatial f).I w i).a j x.2.2 ≤ x.2.1 i →
      x.2.1 i ≤ (widenAt i₀ (σ.spatial f).I w i).b j x.2.2 →
      IsSubmersiveOnAt (n + l) (Total.toAmbient '' (σ.spatial f).M) (cutProj r (e + n) l i)
        (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient := by
  intro i j x hx hbox h1 h2
  rcases eq_or_ne i i₀ with rfl | hi
  · have hJ : boxFamily (widenAt i σ.I fun _ ↦ 1) = boxFamily σ.I := boxFamily_widenAt ..
    let σ₁ := σ.cutDown (widenAt i σ.I fun _ ↦ 1) hJ.subset fun i' j' y hy _ h1' h2' ↦ by
      rcases eq_or_ne i' i with rfl | hi'
      · exact hz y hy
      · rw [widenAt, Function.update_of_ne hi'] at h1' h2'
        exact σ.cut_submersive i' j' y hy h1' h2'
    have hM : σ₁.M = σ.M :=
      inter_eq_left.2 fun y hy ↦ hJ.symm.subset (σ.subset_box y hy)
    have hb := (σ.subset_box _ hx) i
    have h := (σ₁.toPBordSimplex.spatial f).cut_submersive i 0 x
      (show Total.map f x ∈ σ₁.M from hM.symm ▸ hx) ?_ ?_
    · rwa [show (σ₁.toPBordSimplex.spatial f).M = (σ.spatial f).M from
        congrArg (Total.map f ⁻¹' ·) hM] at h
    · show (widenAt i σ.I (fun _ ↦ 1) i).a 0 _ ≤ _
      rw [widenAt, Function.update_self, widenInterval_one]
      exact hb.1.le
    · show _ ≤ (widenAt i σ.I (fun _ ↦ 1) i).b 0 _
      rw [widenAt, Function.update_self, widenInterval_one]
      exact hb.2.le
  · rw [widenAt, Function.update_of_ne hi] at h1 h2
    exact (σ.spatial f).cut_submersive i j x hx h1 h2

/-- The pulled back tangle over widened intervals. -/
def widened {l : ℕ} (w : Fin (l + 1) → ℝ) (f : Fin (l + 1) → Fin 1) : LabelledSimplex a k l :=
  (σ.spatial f).cutDown (widenAt i₀ (σ.spatial f).I w) (boxFamily_widenAt ..).subset
    (cut_submersive_widenAt i₀ σ hz w f)

/-- Widened tangles pull back. -/
theorem widened_spatial {l m : ℕ} (w : Fin (l + 1) → ℝ) (f : Fin (l + 1) → Fin 1)
    (g : Fin (m + 1) → Fin (l + 1)) :
    (widened i₀ σ hz w f).spatial g = widened i₀ σ hz (w ∘ g) (f ∘ g) := by
  have hI : (fun i ↦ (widenAt i₀ (σ.spatial f).I w i).spatial g) =
      widenAt i₀ (σ.spatial (f ∘ g)).I (w ∘ g) := by
    rw [LabelledSimplex.spatial_comp g f σ]
    funext i
    rcases eq_or_ne i i₀ with rfl | hi
    · simp only [widenAt, Function.update_self]
      exact widenInterval_spatial ..
    · simp only [widenAt, Function.update_of_ne hi]
      rfl
  refine LabelledSimplex.ext_label (PBordSimplex.ext hI ?_) fun q _ _ ↦
    σ.label_congr (Prod.ext rfl (ExtSimplex.map_comp g f q.2).symm)
  show Total.map g ⁻¹' ((σ.spatial f).M ∩ Prod.snd ⁻¹' boxFamily _) = _ ∩ _
  rw [← hI, LabelledSimplex.spatial_comp g f σ]
  rfl

/-- Without widening nothing changes. -/
theorem widened_zero : widened i₀ σ hz (fun _ ↦ 0) id = σ := by
  have hI : widenAt i₀ σ.I (fun _ ↦ 0) = σ.I := by
    rw [widenAt, widenInterval_zero, Function.update_eq_self]
  refine LabelledSimplex.ext_label (PBordSimplex.ext ?_ ?_) fun q _ _ ↦
    σ.label_congr (Prod.ext rfl (ExtSimplex.map_id q.2))
  · show widenAt i₀ (σ.spatial id).I (fun _ ↦ 0) = σ.I
    rw [LabelledSimplex.spatial_id, hI]
  · show (σ.spatial id).M ∩ Prod.snd ⁻¹' boxFamily (widenAt i₀ (σ.spatial id).I fun _ ↦ 0) = σ.M
    rw [LabelledSimplex.spatial_id, hI]
    exact inter_eq_left.2 fun x hx ↦ σ.subset_box x hx

/-- The fully widened tangle does not see the indices of the widened direction. -/
theorem widened_one_reindex (θ : ∀ i, Fin (k i + 1) →o Fin (k i + 1))
    (hθ : ∀ i, i ≠ i₀ → θ i = OrderHom.id) :
    (widened i₀ σ hz (fun _ ↦ 1) id).reindex θ = widened i₀ σ hz (fun _ ↦ 1) id := by
  have hI : (fun i ↦ (widenAt i₀ (σ.spatial id).I (fun _ ↦ 1) i).reindex (θ i)) =
      widenAt i₀ (σ.spatial id).I fun _ ↦ 1 := by
    funext i
    rcases eq_or_ne i i₀ with rfl | hi
    · rw [widenAt, Function.update_self, widenInterval_one]
      rfl
    · rw [hθ i hi]
      rfl
  refine LabelledSimplex.ext_label (PBordSimplex.ext hI ?_) fun _ _ _ ↦ rfl
  show (widened i₀ σ hz (fun _ ↦ 1) id).M ∩ Prod.snd ⁻¹'
      boxFamily (fun i ↦ (widenAt i₀ (σ.spatial id).I (fun _ ↦ 1) i).reindex (θ i)) =
    (widened i₀ σ hz (fun _ ↦ 1) id).M
  rw [hI]
  exact inter_eq_left.2 fun x hx ↦ (widened i₀ σ hz (fun _ ↦ 1) id).subset_box x hx

end Path

/-- **A tangle without turns in one direction is idle**: in a class kept by cutting down it lies in
the component of one degenerate in that direction. -/
theorem exists_π₀_mk_idle (R : Local.Sub (Labelled a))
    (hR : ∀ {K : (Fin (e + n) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
      (σ : LabelledSimplex a (fun i ↦ (K.unop i).len) L.unop.len)
      (J : ∀ i, IntSimplex (K.unop i).len L.unop.len) hJ hcut,
      R.Mem (show ((Labelled a).obj K).obj L from σ) →
        R.Mem (show ((Labelled a).obj K).obj L from
          σ.cutDown (k' := fun i ↦ (K.unop i).len) J hJ hcut))
    (i₀ : Fin (e + n)) {K K₀ : (Fin (e + n) → SimplexCategory)ᵒᵖ} (u : K₀ ⟶ K) (w : K ⟶ K₀)
    (hfix : ∀ i, i ≠ i₀ → (w ≫ u).unop i = 𝟙 _) (z : ((Labelled a).obj K) _⦋0⦌)
    (hmem : R.Mem z)
    (hz : ∀ x ∈ (z : LabelledSimplex a (fun i ↦ (K.unop i).len) 0).M,
      IsSubmersiveOnAt (n + 0) (Total.toAmbient '' (z : LabelledSimplex a _ 0).M)
        (cutProj r (e + n) 0 i₀) (Submodule.prod ⊤ (simplexDirection 0)) x.toAmbient) :
    ∃ x : (R.toDiagram.obj K₀) _⦋0⦌,
      SSet.π₀.mk ((R.toDiagram.map u).app (op ⦋0⦌) x) =
        SSet.π₀.mk (⟨z, hmem⟩ : (R.toDiagram.obj K) _⦋0⦌) := by
  let σ : LabelledSimplex a (fun i ↦ (K.unop i).len) 0 := z
  let S := R.toDiagram.obj K
  let σ' : LabelledSimplex a (fun i ↦ (K.unop i).len) 1 :=
    widened i₀ σ hz ![0, 1] fun _ ↦ 0
  have hy : R.Mem (show ((Labelled a).obj K).obj (op ⦋1⦌) from σ') :=
    hR (K := K) (L := op ⦋1⦌) (σ.spatial fun _ ↦ 0) _ _ _
      (show R.Mem (((Labelled a).obj K).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z) from
        R.mem_map _ hmem)
  let y : S _⦋1⦌ := ⟨σ', hy⟩
  have h₁ : S.δ 1 y = ⟨z, hmem⟩ := Subtype.ext ((widened_spatial i₀ σ hz _ _ _).trans
    ((congrArg₂ (widened i₀ σ hz) (funext fun x ↦ by fin_cases x; rfl)
      (Subsingleton.elim _ _)).trans (widened_zero i₀ σ hz)))
  refine ⟨(R.toDiagram.map w).app (op ⦋0⦌) (S.δ 0 y), ?_⟩
  refine Eq.trans (congrArg SSet.π₀.mk (Subtype.ext ?_))
    ((SSet.π₀.sound (SSet.Edge.mk' y)).symm.trans (congrArg SSet.π₀.mk h₁))
  refine Eq.trans (ConcreteCategory.congr_hom (NatTrans.congr_app
    ((Labelled a).map_comp w u) (op ⦋0⦌)) _).symm ?_
  change (σ'.spatial (SimplexCategory.δ (0 : Fin 2)).toOrderHom).reindex
      (fun i ↦ ((w ≫ u).unop i).toOrderHom) = σ'.spatial (SimplexCategory.δ (0 : Fin 2)).toOrderHom
  have e : σ'.spatial (SimplexCategory.δ (0 : Fin 2)).toOrderHom =
      widened i₀ σ hz (fun _ ↦ 1) id :=
    (widened_spatial i₀ σ hz _ _ _).trans (congrArg₂ (widened i₀ σ hz)
      (funext fun x ↦ by fin_cases x; rfl) (Subsingleton.elim _ _))
  rw [e]
  exact widened_one_reindex i₀ σ hz _ fun i hi ↦ by rw [hfix i hi]; rfl

/-- An endomorphism of the plane index fixing the last direction fixes all but the last but one. -/
theorem planeIndex_map_eq_id {J : Fin 2 → SimplexCategory} (θ : J ⟶ J) (hθ : θ 1 = 𝟙 _) (j : ℕ)
    (i : Fin (j + 2)) (hi : i ≠ (Fin.last j).castSucc) : (planeIndex j).map θ i = 𝟙 _ := by
  induction j with
  | zero =>
    obtain rfl : i = 1 := by
      fin_cases i
      · exact absurd rfl hi
      · rfl
    exact hθ
  | succ j ih =>
    induction i using Fin.cases with
    | zero => rfl
    | succ i => exact ih i fun e ↦ hi (by rw [e]; rfl)

variable {k m : ℕ} {P : Type} [TopologicalSpace P]
  {a : C(P, RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (m + 2)))))}

/-- **An edge of the plane without turns from the first of its directions on is idle**, in a class
kept by cutting down. -/
theorem isIdleEdge_of_submersive (R : Local.Sub (Labelled (n := m + 2) a))
    (hR : ∀ {K : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
      (σ : LabelledSimplex a (fun i ↦ (K.unop i).len) L.unop.len)
      (J : ∀ i, IntSimplex (K.unop i).len L.unop.len) hJ hcut,
      R.Mem (show ((Labelled a).obj K).obj L from σ) →
        R.Mem (show ((Labelled a).obj K).obj L from
          σ.cutDown (k' := fun i ↦ (K.unop i).len) J hJ hcut))
    (y : levelPoint (NUpleSimplicialSpace.cells 1 (plane (k + m) R.toDiagram)) 1)
    (hz : ∀ x ∈ (y.1 : LabelledSimplex a
        (fun i ↦ ((planeIndex (k + m)).obj (cellIndex 1 0) i).len) 0).M,
      IsSubmersiveOnAt (m + 2 + 0)
        (Total.toAmbient '' (y.1 : LabelledSimplex a
          (fun i ↦ ((planeIndex (k + m)).obj (cellIndex 1 0) i).len) 0).M)
        (cutProj 0 (k + (m + 2)) 0 (Fin.last (k + m)).castSucc)
        (Submodule.prod ⊤ (simplexDirection 0)) x.toAmbient) :
    IsIdleEdge y := by
  let u := (planeIndex (k + m)).op.map ((cellIndexFunctor 1 2).map
    ((SimplexCategory.σ (0 : Fin 1), 𝟙 ⦋0⦌) :
      ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋0⦌, ⦋0⦌))).op
  let w := (planeIndex (k + m)).op.map ((cellIndexFunctor 1 2).map
    ((SimplexCategory.δ (0 : Fin 2), 𝟙 ⦋0⦌) :
      ((⦋0⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋1⦌, ⦋0⦌))).op
  obtain ⟨x, hx⟩ := exists_π₀_mk_idle R hR (Fin.last (k + m)).castSucc u w (fun i hi ↦ by
    rw [← Functor.map_comp]
    exact planeIndex_map_eq_id _ (SimplexCategory.isTerminalZero.hom_ext _ _) (k + m) i hi)
    y.1 y.2 hz
  exact ⟨x, hx.symm⟩

variable {X V : Type} [TopologicalSpace X] [TopologicalSpace V] {π : C(X, Plane k (m + 2))}

end TangleGeneral.Higher

end
