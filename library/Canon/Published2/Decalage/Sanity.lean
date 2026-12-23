import Canon.Published2.Decalage
import Mathlib.AlgebraicTopology.ExtraDegeneracy
import Mathlib.AlgebraicTopology.SimplicialObject.Op
import Mathlib.AlgebraicTopology.SimplicialSet.NerveCodiscrete
import Mathlib.CategoryTheory.SingleObj

/-!
# Tests for the décalage

* The faces and degeneracies of the décalage of `X` are those of `X` with positive index; at the
  last vertex they are those below the last index.
* The two versions are exchanged by reversing the order, and they differ.
* The augmented simplicial object `X_{n + 1} ⟶ X_0` has an extra degeneracy.
* The décalage of the classifying space `BG` of a group is the contractible simplicial set `EG`
  whose simplices are the tuples of elements of `G`.
-/

namespace Published2.DecalageSanity

universe v u

open CategoryTheory Simplicial Opposite Published2.Decalage

/-! ### Faces and degeneracies -/

/-- The shift functor raises the index of a face by one. -/
theorem shift_map_δ {n : ℕ} (i : Fin (n + 2)) :
    shift.map (SimplexCategory.δ i) = SimplexCategory.δ i.succ := by
  ext j : 3
  induction j using Fin.cases with
  | zero => exact (Fin.succ_succAbove_zero i).symm
  | succ j => exact (Fin.succ_succAbove_succ i j).symm

/-- The shift functor raises the index of a degeneracy by one. -/
theorem shift_map_σ {n : ℕ} (i : Fin (n + 1)) :
    shift.map (SimplexCategory.σ i) = SimplexCategory.σ i.succ := by
  ext j : 3
  induction j using Fin.cases with
  | zero => exact (Fin.predAbove_right_zero (i := i.succ)).symm
  | succ j => exact (Fin.succ_predAbove_succ i j).symm

/-- The shift functor at the last vertex keeps the index of a face. -/
theorem shiftLast_map_δ {n : ℕ} (i : Fin (n + 2)) :
    shiftLast.map (SimplexCategory.δ i) = SimplexCategory.δ i.castSucc := by
  change SimplexCategory.rev.map (shift.map (SimplexCategory.rev.map (SimplexCategory.δ i))) = _
  rw [SimplexCategory.rev_map_δ, shift_map_δ]
  refine (SimplexCategory.rev_map_δ _).trans ?_
  rw [Fin.rev_succ, Fin.rev_rev]

/-- The shift functor at the last vertex keeps the index of a degeneracy. -/
theorem shiftLast_map_σ {n : ℕ} (i : Fin (n + 1)) :
    shiftLast.map (SimplexCategory.σ i) = SimplexCategory.σ i.castSucc := by
  change SimplexCategory.rev.map (shift.map (SimplexCategory.rev.map (SimplexCategory.σ i))) = _
  rw [SimplexCategory.rev_map_σ, shift_map_σ]
  refine (SimplexCategory.rev_map_σ _).trans ?_
  rw [Fin.rev_succ, Fin.rev_rev]

variable {C : Type u} [Category.{v} C] (X : SimplicialObject C)

/-- The décalage of `X` has `X_{n + 1}` in degree `n`. -/
theorem dec_obj (n : ℕ) : ((dec C).obj X) _⦋n⦌ = X _⦋n + 1⦌ := rfl

/-- The face `i` of the décalage is the face `i + 1` of `X`. -/
theorem dec_δ {n : ℕ} (i : Fin (n + 2)) : ((dec C).obj X).δ i = X.δ i.succ :=
  congrArg (fun f => X.map (Quiver.Hom.op f)) (shift_map_δ i)

/-- The degeneracy `i` of the décalage is the degeneracy `i + 1` of `X`. -/
theorem dec_σ {n : ℕ} (i : Fin (n + 1)) : ((dec C).obj X).σ i = X.σ i.succ :=
  congrArg (fun f => X.map (Quiver.Hom.op f)) (shift_map_σ i)

/-- The face `i` of the décalage at the last vertex is the face `i` of `X`. -/
theorem decLast_δ {n : ℕ} (i : Fin (n + 2)) : ((decLast C).obj X).δ i = X.δ i.castSucc :=
  congrArg (fun f => X.map (Quiver.Hom.op f)) (shiftLast_map_δ i)

/-- The degeneracy `i` of the décalage at the last vertex is the degeneracy `i` of `X`. -/
theorem decLast_σ {n : ℕ} (i : Fin (n + 1)) : ((decLast C).obj X).σ i = X.σ i.castSucc :=
  congrArg (fun f => X.map (Quiver.Hom.op f)) (shiftLast_map_σ i)

/-- The décalage at the last vertex is the décalage between two reversals of the order. -/
theorem decLast_eq : decLast C =
    SimplicialObject.opFunctor ⋙ dec C ⋙ SimplicialObject.opFunctor :=
  rfl

/-! ### The extra degeneracy -/

/-- The décalage with its augmentation to `X_0`. -/
def augmented : SimplicialObject.Augmented C where
  left := (dec C).obj X
  right := X _⦋0⦌
  hom := (vertex C).app X

/-- The degeneracy `0` of `X` is an extra degeneracy of the augmented décalage, which therefore
contracts to `X_0`. -/
def extraDegeneracy : (augmented X).ExtraDegeneracy where
  s' := X.σ 0
  s n := X.σ 0
  s'_comp_ε := by
    change X.map (SimplexCategory.σ 0).op ≫ X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op =
      𝟙 (X _⦋0⦌)
    rw [← X.map_comp, ← op_comp,
      Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ SimplexCategory.σ 0) (𝟙 _)]
    exact X.map_id _
  s₀_comp_δ₁ := by
    change X.σ 0 ≫ ((dec C).obj X).δ 1 = X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op ≫ X.σ 0
    rw [dec_δ, ← SimplexCategory.δ_one_eq_const]
    exact X.δ_comp_σ_of_gt (i := 1) (j := 0) Fin.zero_lt_one
  s_comp_δ₀ n := by
    change X.σ 0 ≫ ((dec C).obj X).δ 0 = 𝟙 (X _⦋n + 1⦌)
    rw [dec_δ]
    exact X.δ_comp_σ_succ
  s_comp_δ n i := by
    change X.σ 0 ≫ ((dec C).obj X).δ i.succ = ((dec C).obj X).δ i ≫ X.σ 0
    rw [dec_δ, dec_δ]
    exact X.δ_comp_σ_of_gt (i := i.succ) (j := 0) (Fin.succ_pos i)
  s_comp_σ n i := by
    change X.σ 0 ≫ ((dec C).obj X).σ i.succ = ((dec C).obj X).σ i ≫ X.σ 0
    rw [dec_σ, dec_σ]
    exact (X.σ_comp_σ (i := 0) (j := i.succ) (Fin.zero_le _)).symm

/-! ### Arrows and chains of two arrows -/

section Nerve

variable {D : Type u} [Category.{v} D] {x y z : D} (f : x ⟶ y) (g : y ⟶ z)

/-- The augmentation of an arrow, as a vertex of the décalage of the nerve, is its start. -/
theorem vertex_arrow :
    ((vertex _).app (nerve D)).app (op ⦋0⦌) (ComposableArrows.mk₁ f) = ComposableArrows.mk₀ x :=
  ComposableArrows.ext₀ rfl

/-- As an edge of the décalage a chain of two arrows ends in the composite. -/
theorem dec_mk₂ :
    SimplicialObject.δ ((dec _).obj (nerve D)) 0 (ComposableArrows.mk₂ f g) =
      ComposableArrows.mk₁ (f ≫ g) := by
  rw [dec_δ]
  exact nerve.δ₁_mk₂_eq f g

/-- As an edge of the décalage at the last vertex it ends in the second arrow. -/
theorem decLast_mk₂ :
    SimplicialObject.δ ((decLast _).obj (nerve D)) 0 (ComposableArrows.mk₂ f g) =
      ComposableArrows.mk₁ g := by
  rw [decLast_δ]
  exact nerve.δ₀_mk₂_eq f g

end Nerve

/-! ### The universal covering of the classifying space of a group -/

section Group

variable (G : Type u) [Group G]

/-- The chain of arrows of a group with the arrow `s j * (s i)⁻¹` from the vertex `i` to the
vertex `j`. -/
def chain {n : ℕ} (s : Fin (n + 1) → G) : ComposableArrows (SingleObj G) n where
  obj _ := SingleObj.star G
  map {i j} _ := s j * (s i)⁻¹
  map_id i := mul_inv_cancel (s i)
  map_comp {i j k} _ _ := by
    change s k * (s i)⁻¹ = (s k * (s j)⁻¹) * (s j * (s i)⁻¹)
    simp [mul_assoc]

/-- The arrows of a chain are determined by those out of its first vertex. -/
theorem chain_from_first {n : ℕ} (F : ComposableArrows (SingleObj G) n) :
    chain G (fun i => F.map (homOfLE (Fin.zero_le i))) = F := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  have h := F.map_comp (homOfLE (Fin.zero_le i)) f
  change (F.map (homOfLE (Fin.zero_le j)) : G) * (F.map (homOfLE (Fin.zero_le i)) : G)⁻¹ = F.map f
  rw [Subsingleton.elim (homOfLE (Fin.zero_le j)) (homOfLE (Fin.zero_le i) ≫ f), h]
  exact mul_inv_cancel_right (F.map f : G) _

/-- The décalage of the classifying space of `G` is the simplicial set `EG` of the tuples of
elements of `G`. -/
def universalCover : (dec (Type u)).obj (nerve (SingleObj G)) ≅ nerve (Codiscrete G) :=
  NatIso.ofComponents (fun n => Equiv.toIso
    { toFun := fun F => (Codiscrete.equivFun (n := n.unop.len)).symm fun i =>
        (F : ComposableArrows (SingleObj G) (n.unop.len + 1)).map (homOfLE (Fin.zero_le i.succ))
      invFun := fun s => chain G (Fin.cons 1 (Codiscrete.equivFun (n := n.unop.len) s))
      left_inv := fun F => by
        refine Eq.trans (congrArg (chain G) (funext fun i => ?_)) (chain_from_first G F)
        induction i using Fin.cases with
        | zero => exact ((F : ComposableArrows (SingleObj G) (n.unop.len + 1)).map_id 0).symm
        | succ i => rfl
      right_inv := fun s => by
        refine (Equiv.symm_apply_eq _).2 (funext fun i => ?_)
        change (_ : G) * (1 : G)⁻¹ = _
        rw [inv_one, mul_one]
        rfl }) fun f => by
    ext x
    rfl

end Group

end Published2.DecalageSanity
