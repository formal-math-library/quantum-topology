/-
Disjoint union on the category of chains of a category of oriented families of surfaces.
-/
import Canon.CategoryTheory.Linear.DGSymmetricMonoidal.Strict
import Canon.ChainFactorization.OpenClosedMonoidal
import Canon.StatementNotions.OpenModuli.OrientedCategory

/-!
# Disjoint union of chains

The category of chains of an `OrientedCategory` is a strict differential graded symmetric monoidal
category under disjoint union, with the empty boundary type as unit.

## Main definitions

* `StatementNotions.OpenModuli.OrientedCategory.ChainCategory.disjointUnion`: the structure.
-/

open CategoryTheory Simplicial ChainFactorization ChainDGCategory DGSymmetricMonoidalCategory

universe u

noncomputable section

namespace StatementNotions.OpenModuli.OrientedCategory.ChainCategory

open OrientedSimplicialSet OrientedPairing

variable {L : Type u} {S : OrientedCategory L} {K : Type u} [CommRing K] {d : ℤ}

/-- The isomorphism given by an identification of boundaries: its strips. -/
def relabelIso {X Y : ChainCategory S K d} (e : BoundaryIso X.boundary.1 Y.boundary.1) : X ≅ Y where
  hom := S.stripChain K d e
  inv := S.stripChain K d e.symm
  hom_inv_id := (S.comp_stripChain_stripChain e e.symm).trans (by
    rw [BoundaryIso.self_trans_symm]
    rfl)
  inv_hom_id := (S.comp_stripChain_stripChain e.symm e).trans (by
    rw [BoundaryIso.symm_trans_self]
    rfl)

/-- The fields of disjoint union that concern unions, rebracketing and exchange. -/
@[implicit_reducible]
def unionStructure : DGSymmetricMonoidalCategory K (ChainCategory S K d) where
  tensorObj X Y := ⟨X.boundary.union Y.boundary⟩
  tensorHom {X X' Y Y'} := (S.union X.boundary X'.boundary Y.boundary Y'.boundary).cross K d
  tensorHom_mem := cross_mem _
  d_tensorHom g hf := by
    rw [Units.smul_def, ← Int.cast_smul_eq_zsmul K]
    exact boundary_cross _ hf g
  tensorHom_id X Y := (S.union_stripChain _ _).trans (by
    rw [BoundaryIso.union_refl_refl]
    rfl)
  tensorHom_comp f' g _ hf hg' := by
    rw [Units.smul_def, ← Int.cast_smul_eq_zsmul K]
    exact S.comp_union f' g hf hg'
  associator X Y Z :=
    relabelIso (BoundaryIso.assoc X.boundary.1 Y.boundary.1 Z.boundary.1)
  associator_mem _ _ _ := ⟨S.stripChain_mem _, S.boundary_stripChain _⟩
  associator_naturality f g h := S.comp_union_assoc f g h
  braiding X Y := relabelIso (BoundaryIso.swap X.boundary.1 Y.boundary.1)
  braiding_mem _ _ := ⟨S.stripChain_mem _, S.boundary_stripChain _⟩
  braiding_naturality hf hg := by
    rw [Units.smul_def, ← Int.cast_smul_eq_zsmul K]
    exact S.comp_union_swap hf hg
  pentagon W X Y Z := by
    show (S.comp _ _ _).cross K d ((S.comp _ _ _).cross K d ((S.union _ _ _ _).cross K d
        (S.stripChain K d _) (S.stripChain K d _)) (S.stripChain K d _))
          ((S.union _ _ _ _).cross K d (S.stripChain K d _) (S.stripChain K d _)) =
      (S.comp _ _ _).cross K d (S.stripChain K d _) (S.stripChain K d _)
    rw [union_stripChain, union_stripChain, comp_stripChain_stripChain, comp_stripChain_stripChain,
      comp_stripChain_stripChain]
    exact congrArg _ ((BoundaryIso.trans_assoc _ _ _).symm.trans BoundaryIso.assoc_pentagon)
  hexagon X Y Z := by
    show (S.comp _ _ _).cross K d ((S.comp _ _ _).cross K d (S.stripChain K d _)
        (S.stripChain K d _)) (S.stripChain K d _) =
      (S.comp _ _ _).cross K d ((S.comp _ _ _).cross K d ((S.union _ _ _ _).cross K d
        (S.stripChain K d _) (S.stripChain K d _)) (S.stripChain K d _))
          ((S.union _ _ _ _).cross K d (S.stripChain K d _) (S.stripChain K d _))
    rw [union_stripChain, union_stripChain, comp_stripChain_stripChain, comp_stripChain_stripChain,
      comp_stripChain_stripChain, comp_stripChain_stripChain]
    exact congrArg _ (((BoundaryIso.trans_assoc _ _ _).symm.trans BoundaryIso.swap_hexagon).trans
      (BoundaryIso.trans_assoc _ _ _))
  symmetry X Y := (S.comp_stripChain_stripChain _ _).trans (by
    rw [BoundaryIso.swap_trans_swap]
    rfl)

/-- Strips that keep every position are the identity. -/
theorem relabelIso_eq_eqToHom {X Y : ChainCategory S K d}
    (e : BoundaryIso X.boundary.1 Y.boundary.1) (hc : ∀ c, (e.closed c).val = c.val)
    (ho : ∀ o, (e.intervals o).val = o.val) : ∃ h : X = Y, (relabelIso e).hom = eqToHom h := by
  obtain ⟨α⟩ := X
  obtain ⟨β⟩ := Y
  obtain rfl : α = β := Subtype.ext (OpenClosed.boundary_eq e hc ho)
  refine ⟨rfl, ?_⟩
  obtain rfl : e = BoundaryIso.refl α.1 := BoundaryIso.ext_apply hc ho
  rfl

section Strict

attribute [local instance] unionStructure

theorem associator_eq_eqToHom (X Y Z : ChainCategory S K d) :
    ∃ h : tensorObj (R := K) (tensorObj (R := K) X Y) Z =
        tensorObj (R := K) X (tensorObj (R := K) Y Z),
      (associator (R := K) X Y Z).hom = eqToHom h :=
  relabelIso_eq_eqToHom (X := tensorObj (R := K) (tensorObj (R := K) X Y) Z)
    (Y := tensorObj (R := K) X (tensorObj (R := K) Y Z))
    (BoundaryIso.assoc X.boundary.1 Y.boundary.1 Z.boundary.1) (fun _ => rfl) fun _ => rfl

theorem unitLeft_eq_eqToHom (X : ChainCategory S K d) :
    ∃ h : tensorObj (R := K) ⟨OpenBoundary.empty L⟩ X = X,
      (relabelIso (X := tensorObj (R := K) ⟨OpenBoundary.empty L⟩ X) (Y := X)
        X.boundary.emptyUnion).hom = eqToHom h :=
  relabelIso_eq_eqToHom _ (fun _ => rfl) fun _ => rfl

theorem braiding_empty_eq_eqToHom (X : ChainCategory S K d) :
    ∃ h : tensorObj (R := K) X ⟨OpenBoundary.empty L⟩ =
        tensorObj (R := K) ⟨OpenBoundary.empty L⟩ X,
      (braiding (R := K) X ⟨OpenBoundary.empty L⟩).hom = eqToHom h :=
  relabelIso_eq_eqToHom (X := tensorObj (R := K) X ⟨OpenBoundary.empty L⟩)
    (Y := tensorObj (R := K) ⟨OpenBoundary.empty L⟩ X)
    (BoundaryIso.swap X.boundary.1 (OpenBoundary.empty L).1)
    (OpenClosed.swap_empty_val (K := K) (d := d) ⟨X.boundary.1⟩).1
    (OpenClosed.swap_empty_val (K := K) (d := d) ⟨X.boundary.1⟩).2

/-- The union of the empty surface with a surface is that surface. -/
theorem tensorHom_empty_left {X Y : ChainCategory S K d} (f : X ⟶ Y) :
    tensorHom (R := K) (𝟙 (⟨OpenBoundary.empty L⟩ : ChainCategory S K d)) f ≫
        eqToHom (unitLeft_eq_eqToHom Y).fst = eqToHom (unitLeft_eq_eqToHom X).fst ≫ f := by
  rw [← (unitLeft_eq_eqToHom Y).snd, ← (unitLeft_eq_eqToHom X).snd]
  exact S.comp_union_empty f

/-- The union of a surface with the empty surface is that surface. -/
theorem tensorHom_empty_right {X Y : ChainCategory S K d} (f : X ⟶ Y) :
    tensorHom (R := K) f (𝟙 (⟨OpenBoundary.empty L⟩ : ChainCategory S K d)) ≫
        eqToHom ((braiding_empty_eq_eqToHom Y).fst.trans (unitLeft_eq_eqToHom Y).fst) =
      eqToHom ((braiding_empty_eq_eqToHom X).fst.trans (unitLeft_eq_eqToHom X).fst) ≫ f := by
  induction f using DirectSum.Decomposition.inductionOn
      (ChainDGCategory.homDeg (R := K) X Y) with
  | zero => simp
  | @homogeneous p f =>
    have h := braiding_naturality (R := K) f.2
      (ChainDGCategory.id_mem (R := K) (⟨OpenBoundary.empty L⟩ : ChainCategory S K d))
    rw [mul_zero, Int.negOnePow_zero, one_smul, (braiding_empty_eq_eqToHom X).snd,
      (braiding_empty_eq_eqToHom Y).snd] at h
    rw [← eqToHom_trans (braiding_empty_eq_eqToHom Y).fst (unitLeft_eq_eqToHom Y).fst,
      ← Category.assoc, h, Category.assoc, tensorHom_empty_left, ← Category.assoc, eqToHom_trans]
  | add f g hf hg => simp only [map_add, LinearMap.add_apply, Preadditive.add_comp,
      Preadditive.comp_add, hf, hg]

end Strict

/-- The category of chains is symmetric monoidal under disjoint union of boundary types and of
surfaces, strictly so, with the empty boundary type as unit.

See more: costello-tcft-calabi-yau p.20 -/
instance disjointUnion : StrictUnitalDGSymmetricMonoidalCategory K (ChainCategory S K d) where
  toDGSymmetricMonoidalCategory := unionStructure
  tensor_assoc X Y Z := (associator_eq_eqToHom X Y Z).fst
  associator_eq X Y Z := (associator_eq_eqToHom X Y Z).snd
  unit := ⟨OpenBoundary.empty L⟩
  unit_tensor X := (unitLeft_eq_eqToHom X).fst
  tensor_unit X := (braiding_empty_eq_eqToHom X).fst.trans (unitLeft_eq_eqToHom X).fst
  unit_tensorHom f := tensorHom_empty_left f
  tensorHom_unit f := tensorHom_empty_right f
  braiding_unit X := (braiding_empty_eq_eqToHom X).snd

end StatementNotions.OpenModuli.OrientedCategory.ChainCategory

end
