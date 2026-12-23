import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.BoundaryFamily
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.CellPoints
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.Shape
import Canon.TangleGeneral.DimensionOne.Proofs.Origin

/-!
# The outer part of the shape of a birth as configurations

Away from the interiors of its halves the zigzag of a signed turn is vertical: three strands
through the middle time at the start, one strand at either outer time, moving to the origin along
the edge, and one strand at the origin at the end.  So this part of the shape, with the signed
turns, goes to configurations in two colours with intervals of time.

## Main definitions

* `TangleGeneral.DimensionOne.outerPoints`: the points over a time of the long cell.
* `TangleGeneral.DimensionOne.outerConfigurations k`: the map to the configurations.

## Main results

-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherTangle HigherCat
open SSet.stdSimplex (asOrderHom)
open TangleGeneral.Generation (forgetSign edgeTime edgeTime_comp edgeTime_const)
open TangleGeneral.Labels (LabelledSimplex)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.DimensionOne

variable {k l m : ℕ}

/-- A selection of the long cell in a direction of the space. -/
def spaceSelect {K : Fin (k + 1) → SimplexCategory} (g : K ⟶ longCell k) (i : Fin (k + 0)) :
    Fin ((K i.castSucc).len + 1) →o Fin 2 where
  toFun x := Fin.cast (congrArg (· + 1) (len_longCell_castSucc k i)) ((g i.castSucc).toOrderHom x)
  monotone' _ _ h := (g i.castSucc).toOrderHom.monotone h

/-- A selection of the long cell in the time. -/
def timeSelect {K : Fin (k + 1) → SimplexCategory} (g : K ⟶ longCell k) :
    Fin ((K (Fin.last k)).len + 1) →o Fin 3 where
  toFun x := Fin.cast (congrArg (· + 1) (len_longCell_last k)) ((g (Fin.last k)).toOrderHom x)
  monotone' _ _ h := (g (Fin.last k)).toOrderHom.monotone h

/-- The sign of a family of signs: that of its first vertex. -/
def firstSign (b : C(ExtSimplex l, Bool)) : ℝ :=
  signOf (b (ExtSimplex.vertex 0))

/-- A family of signs is constant. -/
theorem firstSign_comp (b : C(ExtSimplex l, Bool)) (f : Fin (m + 1) → Fin (l + 1)) :
    firstSign (b.comp ⟨ExtSimplex.map f, ExtSimplex.continuous_map f⟩) = firstSign b := by
  have := ExtSimplex.preconnectedSpace l
  exact congrArg signOf (PreconnectedSpace.constant inferInstance b.continuous)

/-- A point on the line of a family of directions, with a coefficient. -/
def lineCurve (u : Directions k l) (c : ExtSimplex l → ℝ) (hc : ExtSimplex.IsSmooth c) :
    DimensionZero.ExtCurve (k + 0) l where
  toFun s := c s • u.curve.toFun s
  smooth := by
    obtain ⟨F, hF, e⟩ := hc
    obtain ⟨G, hG, e'⟩ := u.curve.smooth
    exact ⟨fun z ↦ F z • G z, hF.smul hG, fun s ↦ congrArg₂ (· • ·) (e s) (e' s)⟩

/-- Points on the line with coefficients that stay apart and are at most one half. -/
def linePoints {ι : Type} (u : Directions k l) (c : ι → ExtSimplex l → ℝ)
    (hc : ∀ j, ExtSimplex.IsSmooth (c j)) (hle : ∀ j s, |c j s| ≤ 1 / 2)
    (hinj : ∀ s, Function.Injective fun j ↦ c j s) : CubePoints k l ι where
  curve j := lineCurve u (c j) (hc j)
  abs_lt j s i := by
    change |c j s * u.curve.toFun s i| < 1
    rw [abs_mul]
    exact (mul_le_mul (hle j s) (u.abs_le s i) (abs_nonneg _) (by norm_num)).trans_lt (by norm_num)
  injective s _ _ e := hinj s (smul_left_injective ℝ (u.ne_zero s) e)

/-- The coefficients of the three strands of the middle time. -/
def middleCoefficient : Fin 3 → ℝ :=
  ![-(1 / 2), 0, 1 / 2]

/-- The three strands of the middle time. -/
def middlePoints (u : Directions k l) : CubePoints k l (Fin 3) :=
  linePoints u (fun j _ ↦ middleCoefficient j)
    (fun j ↦ ⟨fun _ ↦ middleCoefficient j, contDiff_const, fun _ ↦ rfl⟩)
    (fun j _ ↦ by fin_cases j <;> norm_num [middleCoefficient])
    fun _ i j h ↦ by
      fin_cases i <;> fin_cases j <;> first | rfl | norm_num [middleCoefficient] at h

/-- The colours of the three strands. -/
def middleColour (b : C(ExtSimplex l, Bool)) (j : Fin 3) : C(ExtSimplex l, Bool) :=
  (⟨fun x ↦ if j = 1 then !x else x, continuous_of_discreteTopology⟩ : C(Bool, Bool)).comp b

/-- The coefficient of a strand at an outer time. -/
def sideCoefficient {L : SimplexCategory} (x : Fin 3) (b : C(ExtSimplex L.len, Bool))
    (φ : L ⟶ ⦋1⦌) (s : ExtSimplex L.len) : ℝ :=
  ((x : ℕ) - 1 : ℝ) * (firstSign b / 2) * (1 - edgeTime L φ s.1)

/-- The strand at an outer time. -/
def sidePoints {L : SimplexCategory} (u : Directions k L.len) (x : Fin 3)
    (b : C(ExtSimplex L.len, Bool)) (φ : L ⟶ ⦋1⦌) : CubePoints k L.len Unit :=
  linePoints u (fun _ ↦ sideCoefficient x b φ)
    (fun _ ↦ ⟨fun z ↦ ((x : ℕ) - 1 : ℝ) * (firstSign b / 2) * (1 - edgeTime L φ z),
      contDiff_const.mul (contDiff_const.sub (Generation.contDiff_edgeTime L φ)), fun _ ↦ rfl⟩)
    (fun _ s ↦ by
      have h : abs (((x : ℕ) : ℝ) - 1) ≤ 1 := by fin_cases x <;> norm_num
      have h₀ : 0 ≤ edgeTime L φ s.1 := Real.smoothTransition.nonneg _
      have h₁ : edgeTime L φ s.1 ≤ 1 := Real.smoothTransition.le_one _
      have h₂ : abs (firstSign b / 2) = 1 / 2 := by
        unfold firstSign signOf
        split_ifs <;> norm_num
      rw [sideCoefficient, abs_mul, abs_mul, h₂, abs_of_nonneg (sub_nonneg.2 h₁)]
      nlinarith [abs_nonneg (((x : ℕ) : ℝ) - 1)])
    fun _ _ _ _ ↦ rfl

/-- **The configuration over a time of the long cell.** -/
def outerPoints {L : SimplexCategory} (u : Directions k L.len) (x : Fin 3)
    (b : C(ExtSimplex L.len, Bool)) (φ : L ⟶ ⦋1⦌) :
    LabelledSimplex (basePlanes k Bool) (fun _ ↦ 1) L.len :=
  if x = 1 then cellPoints (middlePoints u) (middleColour b)
  else cellPoints (sidePoints u x b φ) fun _ ↦ b

/-- Its intervals are standard. -/
theorem outerPoints_I {L : SimplexCategory} (u : Directions k L.len) (x : Fin 3)
    (b : C(ExtSimplex L.len, Bool)) (φ : L ⟶ ⦋1⦌) :
    (outerPoints u x b φ).I = fun _ ↦ standardIntervals 1 L.len := by
  rw [outerPoints]
  split_ifs <;> rfl

/-- **The configuration commutes with maps of simplices.** -/
theorem outerPoints_spatial {L L' : SimplexCategory} (u : Directions k L.len) (x : Fin 3)
    (b : C(ExtSimplex L.len, Bool)) (φ : L ⟶ ⦋1⦌) (θ : L' ⟶ L) :
    (outerPoints u x b φ).spatial θ.toOrderHom = outerPoints (u.spatial θ.toOrderHom) x
      (b.comp ⟨ExtSimplex.map θ.toOrderHom, ExtSimplex.continuous_map _⟩) (θ ≫ φ) := by
  rw [outerPoints, outerPoints]
  split_ifs
  · rw [cellPoints_spatial]
    rfl
  · rw [cellPoints_spatial]
    refine cellPoints_congr (fun j ↦ ⟨j, ?_, rfl⟩) fun j ↦ ⟨j, ?_⟩ <;>
    · funext s
      change sideCoefficient x b φ (ExtSimplex.map θ.toOrderHom s) •
          u.curve.toFun (ExtSimplex.map θ.toOrderHom s) =
        sideCoefficient x _ (θ ≫ φ) s • u.curve.toFun (ExtSimplex.map θ.toOrderHom s)
      rw [sideCoefficient, sideCoefficient, firstSign_comp, edgeTime_comp]

/-- At the end of the edge the two outer times carry the same configuration. -/
theorem outerPoints_eq_of_end {L : SimplexCategory} (u : Directions k L.len) {x x' : Fin 3}
    (hx : x ≠ 1) (hx' : x' ≠ 1) (b : C(ExtSimplex L.len, Bool)) {φ : L ⟶ ⦋1⦌}
    (hφ : ∀ j, φ.toOrderHom j = 1) : outerPoints u x b φ = outerPoints u x' b φ := by
  rw [outerPoints, outerPoints, if_neg hx, if_neg hx']
  have e : φ = SimplexCategory.const L ⦋1⦌ 1 :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext hφ))
  refine cellPoints_congr (fun j ↦ ⟨j, ?_, rfl⟩) fun j ↦ ⟨j, ?_⟩ <;>
  · funext s
    change sideCoefficient x b φ s • _ = sideCoefficient x' b φ s • _
    rw [sideCoefficient, sideCoefficient, e, edgeTime_const]
    simp

/-- A selection missing an index of a direction leaves none of the points. -/
theorem reindex_outerPoints_eq {L : SimplexCategory} {J : Fin (k + 0) → ℕ}
    (h : ∀ i, Fin (J i + 1) →o Fin 2) (u : Directions k L.len) (x x' : Fin 3)
    (b : C(ExtSimplex L.len, Bool)) (φ : L ⟶ ⦋1⦌) (hi : ∃ i, ¬ Function.Surjective (h i)) :
    (outerPoints u x b φ).reindex h = (outerPoints u x' b φ).reindex h := by
  have empty : ∀ x z, z ∉ ((outerPoints u x b φ).reindex h).M := by
    intro x z hz
    obtain ⟨i, hi⟩ := hi
    obtain ⟨h₀, hbox⟩ := hz
    change z.2 ∈ boxFamily fun i ↦ ((outerPoints u x b φ).I i).reindex (h i) at hbox
    rw [outerPoints_I] at hbox
    have habs : |z.2.1 i| < 1 := by
      rw [outerPoints] at h₀
      split_ifs at h₀ <;>
      · obtain ⟨j, e⟩ := (mem_cellPoints_M _ _ _).1 h₀
        rw [e]
        exact CubePoints.abs_lt _ _ _ _
    have hconst : h i 0 = h i (Fin.last _) := by
      by_contra hne
      refine hi fun y ↦ ?_
      have hle : h i 0 ≤ h i (Fin.last _) := (h i).monotone (Fin.zero_le _)
      by_cases hy : y = h i 0
      · exact ⟨0, hy.symm⟩
      · exact ⟨Fin.last _, by omega⟩
    obtain ⟨h₁, h₂⟩ := hbox i
    dsimp only [IntSimplex.reindex] at h₁ h₂
    rw [← hconst] at h₂
    exact not_mem_standardIntervals (h i 0) z.2.2 habs ⟨h₁.le, h₂.le⟩
  refine LabelledSimplex.ext_label (PBordSimplex.ext ?_ (Set.ext fun z ↦
    iff_of_false (empty x z) (empty x' z))) fun q hq _ ↦ (empty x _ hq).elim
  change (fun i ↦ ((outerPoints u x b φ).I i).reindex (h i)) =
    fun i ↦ ((outerPoints u x' b φ).I i).reindex (h i)
  rw [outerPoints_I, outerPoints_I]

/-- A missed end in a direction of the space is a missed index. -/
theorem not_surjective_spaceSelect {K : Fin (k + 1) → SimplexCategory} {g : K ⟶ longCell k}
    {i : Fin k} (hi : ¬ Function.Surjective (g i.castSucc).toOrderHom) :
    ¬ Function.Surjective (spaceSelect g i) := fun h ↦ hi fun y ↦
  (h (Fin.cast (congrArg (· + 1) (len_longCell_castSucc k i)) y)).imp fun _ e ↦
    Fin.cast_injective _ e

/-- In the outer part the configuration does not depend on the first time selected. -/
theorem reindex_outerPoints_select {K K' : Fin (k + 1) → SimplexCategory} (g : K ⟶ longCell k)
    {L : SimplexCategoryᵒᵖ} (w : (Δ[1] : SSet.{0}).obj L)
    (hmem : (birthShapeOuter k).Mem (K := op K) (l := L) (ULift.up g, w)) (a : K' ⟶ K)
    (u : Directions k L.unop.len) (b : C(ExtSimplex L.unop.len, Bool)) :
    (outerPoints u (timeSelect g 0) b (SSet.stdSimplex.objEquiv w)).reindex (spaceSelect (a ≫ g)) =
      (outerPoints u (timeSelect (a ≫ g) 0) b (SSet.stdSimplex.objEquiv w)).reindex
        (spaceSelect (a ≫ g)) := by
  by_cases hsp : ∃ i : Fin k, ¬ Function.Surjective (g i.castSucc).toOrderHom
  · obtain ⟨i, hi⟩ := hsp
    refine reindex_outerPoints_eq _ _ _ _ _ _ ⟨i, not_surjective_spaceSelect fun hs ↦ hi ?_⟩
    exact fun y ↦ let ⟨x, hx⟩ := hs y; ⟨(a i.castSucc).toOrderHom x, hx⟩
  have hsame : ∀ (_ : ∀ x y, (g (Fin.last k)).toOrderHom x = (g (Fin.last k)).toOrderHom y),
      timeSelect g 0 = timeSelect (a ≫ g) 0 := fun h ↦
    congrArg (Fin.cast (congrArg (· + 1) (len_longCell_last k)))
      (h 0 ((a (Fin.last k)).toOrderHom 0))
  rcases hmem with ⟨-, h | h⟩ | ⟨hav, h | ⟨i, hi⟩⟩
  · exact absurd h hsp
  · rw [hsame h]
  · refine congrArg (LabelledSimplex.reindex _) (outerPoints_eq_of_end u
      (fun e ↦ hav 0 ?_) (fun e ↦ hav ((a (Fin.last k)).toOrderHom 0) ?_) b fun j ↦ h j)
    · exact (congrArg Fin.val e :)
    · exact (congrArg Fin.val e :)
  · change (g i).toOrderHom 0 ≠ 0 ∨ (g i).toOrderHom (Fin.last _) ≠ Fin.last _ at hi
    cases i using Fin.lastCases with
    | cast i =>
      refine absurd ⟨i, fun hs ↦ ?_⟩ hsp
      obtain ⟨x, hx⟩ := hs 0
      obtain ⟨y, hy⟩ := hs (Fin.last _)
      exact hi.elim (fun hi ↦ hi (le_antisymm (hx ▸ (g i.castSucc).toOrderHom.monotone
        (Fin.zero_le x)) (Fin.zero_le _))) fun hi ↦ hi (le_antisymm (Fin.le_last _)
          (hy ▸ (g i.castSucc).toOrderHom.monotone (Fin.le_last y)))
    | last =>
      refine congrArg (fun x ↦ (outerPoints u x b _).reindex _) (hsame fun x y ↦ Fin.ext ?_)
      have h₀ := (g (Fin.last k)).toOrderHom.monotone (Fin.zero_le x)
      have h₁ := (g (Fin.last k)).toOrderHom.monotone (Fin.le_last x)
      have h₂ := (g (Fin.last k)).toOrderHom.monotone (Fin.zero_le y)
      have h₃ := (g (Fin.last k)).toOrderHom.monotone (Fin.le_last y)
      simp only [Fin.le_def] at h₀ h₁ h₂ h₃
      simp only [Fin.ne_iff_vne, Fin.val_zero, Fin.val_last, len_longCell_last] at hi
      have : ∀ x, ((g (Fin.last k)).toOrderHom x : ℕ) ≠ 1 := hav
      have := this 0
      have := hav (Fin.last _)
      change ((g (Fin.last k)).toOrderHom (Fin.last _) : ℕ) ≠ 1 at this
      have := len_longCell_last k
      have := ((g (Fin.last k)).toOrderHom (Fin.last _)).isLt
      omega

/-- The value on a simplex of the shape. -/
def outerValue {K : (Fin (k + 1) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (g : K.unop ⟶ longCell k) (w : (Δ[1] : SSet.{0}).obj L) (θ : (signedTurns k).obj L) :
    ((timedLabelled (basePlanes k Bool)).obj K).obj L :=
  ((outerPoints (turnDirections ((forgetSign 0 k).app L θ)) (timeSelect g 0)
        (ContinuousMap.snd.comp (Generation.signedTurnsVal θ))
        (SSet.stdSimplex.objEquiv w)).reindex (spaceSelect g),
    (standardIntervals 2 L.unop.len).reindex (timeSelect g))

/-- A value over a map of simplices. -/
theorem outerValue_spatial {K : (Fin (k + 1) → SimplexCategory)ᵒᵖ} {L L' : SimplexCategoryᵒᵖ}
    (g : K.unop ⟶ longCell k) (w : (Δ[1] : SSet.{0}).obj L) (θ : (signedTurns k).obj L)
    (f : L ⟶ L') :
    ((timedLabelled (basePlanes k Bool)).obj K).map f (outerValue g w θ) =
      outerValue g ((Δ[1] : SSet.{0}).map f w) ((signedTurns k).map f θ) := by
  refine Prod.ext ?_ rfl
  refine (LabelledSimplex.spatial_reindex f.unop.toOrderHom _ _).trans ?_
  exact congrArg (LabelledSimplex.reindex _)
    (outerPoints_spatial _ _ _ (SSet.stdSimplex.objEquiv w) f.unop)

/-- A value in further selections. -/
theorem outerValue_reindex {K K' : (Fin (k + 1) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (g : K.unop ⟶ longCell k) (w : (Δ[1] : SSet.{0}).obj L) (θ : (signedTurns k).obj L)
    (hmem : (birthShapeOuter k).Mem (K := K) (l := L) (ULift.up g, w)) (a : K ⟶ K') :
    ((timedLabelled (basePlanes k Bool)).map a).app L (outerValue g w θ) =
      outerValue (a.unop ≫ g) w θ := by
  refine Prod.ext ?_ rfl
  refine (LabelledSimplex.reindex_comp (spaceSelect g)
    (fun i ↦ (a.unop i.castSucc).toOrderHom) _).trans ?_
  exact reindex_outerPoints_select g w hmem a.unop _ _

variable (k) in
/-- **The outer part of the shape with signed turns, as configurations with intervals of time.** -/
def outerConfigurations :
    (birthShapeOuter k).toDiagram ⋙ tensorRight (signedTurns k) ⟶
      timedLabelled (basePlanes k Bool) where
  app K :=
    { app := fun L ↦ TypeCat.ofHom fun z ↦ outerValue (ULift.down z.1.1.1) z.1.1.2 z.2
      naturality := fun L L' f ↦ by
        ext z : 3
        exact (outerValue_spatial (ULift.down z.1.1.1) z.1.1.2 z.2 f).symm }
  naturality K K' a := by
    ext L z : 4
    exact (outerValue_reindex (ULift.down z.1.1.1) z.1.1.2 z.2 z.1.2 a).symm

end TangleGeneral.DimensionOne
