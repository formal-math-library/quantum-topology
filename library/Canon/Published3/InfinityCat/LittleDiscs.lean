import Canon.AlgebraicTopology.Operad.LittleDisks.Disk
import Canon.FactorizationHomology.SurfaceOperad
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The ∞-operad of little discs

The rectilinear embeddings `v ↦ a v + b`, `a > 0`, of the open unit disc of `ℝⁿ` in itself, taken in
tuples with disjoint images, are the operations of the little `n`-discs operad. We define its
topological category of operators and the ∞-operad which is the homotopy coherent nerve of it.

## Main definitions

* `Published3.LittleDiscs n`: the topological category of operators.
* `Published3.littleDiscsOperad n`: the ∞-operad.
* `Published3.littleDiscsProj n`: its map to the nerve of pointed finite sets.
-/

noncomputable section

namespace Published3

open CategoryTheory _root_.InfinityCat Metric

/-- The open unit disc of `ℝⁿ`, as the only object of a topological category. -/
def UnitDisc (_n : ℕ) : Type 1 :=
  PUnit

namespace UnitDisc

variable {n : ℕ}

/-- A morphism is a rectilinear embedding `v ↦ a v + b`, `a > 0`, of the disc in itself. -/
instance : Category.{0} (UnitDisc n) where
  Hom _ _ := _root_.Operad.LittleDisk (EuclideanSpace ℝ (Fin n))
  id _ := ⟨1, 0, one_pos, by simp, fun _ => rfl⟩
  comp d e := e.comp d
  id_comp d := by ext <;> simp [_root_.Operad.LittleDisk.comp]
  comp_id d := by ext <;> simp [_root_.Operad.LittleDisk.comp]
  assoc d e f := by
    ext <;> simp [_root_.Operad.LittleDisk.comp, mul_assoc, mul_smul, add_assoc]

instance (X Y : UnitDisc n) : TopologicalSpace (X ⟶ Y) :=
  inferInstanceAs (TopologicalSpace (_root_.Operad.LittleDisk (EuclideanSpace ℝ (Fin n))))

/-- Composition of rectilinear embeddings is continuous. -/
theorem continuous_comp (X Y Z : UnitDisc n) :
    Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2 := by
  have h : Continuous fun d : _root_.Operad.LittleDisk (EuclideanSpace ℝ (Fin n)) =>
    (d.radius, d.centre) := continuous_induced_dom
  have h₁ := h.comp (continuous_fst (X := X ⟶ Y) (Y := Y ⟶ Z))
  have h₂ := h.comp (continuous_snd (X := X ⟶ Y) (Y := Y ⟶ Z))
  exact continuous_induced_rng.2
    ((h₂.fst.mul h₁.fst).prodMk ((h₂.fst.smul h₁.snd).add h₂.snd))

/-- The points of the disc, which a rectilinear embedding `v ↦ a v + b` moves. -/
def points (n : ℕ) : UnitDisc n ⥤ Type where
  obj _ := ball (0 : EuclideanSpace ℝ (Fin n)) 1
  map d := ↾fun v => ⟨d.radius • v + d.centre, by
    have hv := mem_ball_zero_iff.1 v.2
    have h := norm_add_le (d.radius • (v : EuclideanSpace ℝ (Fin n))) d.centre
    rw [norm_smul, Real.norm_of_nonneg d.radius_pos.le] at h
    rw [mem_ball_zero_iff]
    nlinarith [d.radius_pos, d.radius_add_norm_le]⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun v => Subtype.ext <|
    show (1 : ℝ) • (v : EuclideanSpace ℝ (Fin n)) + 0 = v by simp
  map_comp d e := ConcreteCategory.hom_ext _ _ fun v => Subtype.ext <|
    show (e.radius * d.radius) • (v : EuclideanSpace ℝ (Fin n)) + (e.radius • d.centre + e.centre) =
      e.radius • (d.radius • (v : EuclideanSpace ℝ (Fin n)) + d.centre) + e.centre by
    rw [smul_add, mul_smul, add_assoc]

end UnitDisc

/-- **The category of operators of the little `n`-discs operad**, a topological category. Its
objects are the finite families `⟨m⟩` of copies of the open unit disc `D` of `ℝⁿ`. A morphism from
`⟨m⟩` to `⟨l⟩` is a map `α` of pointed sets together with, for every `j`, rectilinear embeddings
`D → D`, `v ↦ a v + b` with `a > 0`, one for every `i` with `α i = j`, whose images are disjoint.
The morphisms from `⟨k⟩` to `⟨1⟩` that send no `i` to the base point are the operations with `k`
inputs.

See more: lurie-classification-tft-cobordism-hypothesis p.89
Convention: the operad is given by its topological category of operators. -/
abbrev LittleDiscs (n : ℕ) : Type 1 :=
  OperadicNerve.Fam (UnitDisc.points n) UnitDisc.continuous_comp

/-- **The ∞-operad of little `n`-discs**: the homotopy coherent nerve of the topological category of
operators of the little discs operad.

See more: lurie-classification-tft-cobordism-hypothesis p.89
Convention: the operad is given as an ∞-operad, the nerve of its category of operators. -/
def littleDiscsOperad (n : ℕ) : SSet.{1} :=
  OperadicNerve (UnitDisc.points n) UnitDisc.continuous_comp

/-- The structure map of the ∞-operad of little `n`-discs, to the nerve of pointed finite sets: it
keeps the map `α` of pointed sets of a morphism and forgets its embeddings.

See more: standard textbooks -/
def littleDiscsProj (n : ℕ) : littleDiscsOperad n ⟶ NFin.{1} :=
  OperadicNerve.proj _ _

end Published3
