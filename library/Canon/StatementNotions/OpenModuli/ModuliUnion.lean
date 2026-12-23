/-
Disjoint union of open surfaces as a symmetric monoidal structure on chains.
-/
import Canon.CategoryTheory.Linear.DGSymmetricMonoidal.Strict
import Canon.ChainFactorization.OpenClosedMonoidal
import Canon.StatementNotions.OpenModuli.ModuliDifferential

/-!
# Disjoint union of open surfaces

Disjoint union makes the category of chains on the moduli spaces of open surfaces symmetric
monoidal.  Open topological conformal field theories are its symmetric monoidal functors to
complexes.

## Main definitions

* `StatementNotions.OpenModuli.ModuliChains.disjointUnion`: the symmetric monoidal structure.
-/

open CategoryTheory ChainFactorization ChainDGCategory DGSymmetricMonoidalCategory

universe u

noncomputable section

namespace StatementNotions.OpenModuli.ModuliChains

open SurfaceChains

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u}

/-- The isomorphism that an identification of boundaries gives: its strips. -/
abbrev stripsIso {X Y : ModuliChains K d L} (e : BoundaryIso X.boundary.1 Y.boundary.1) :
    X ≅ Y where
  hom := strips K d e
  inv := strips K d e.symm
  hom_inv_id := comp_strips_symm e
  inv_hom_id := comp_strips_symm e.symm

/-- The fields of disjoint union that concern unions, rebracketing and exchange. -/
@[implicit_reducible]
def unionStructure : DGSymmetricMonoidalCategory K (ModuliChains K d L) where
  tensorObj X Y := ⟨X.boundary.union Y.boundary⟩
  tensorHom {X X' Y Y'} := SurfaceChains.union K d X.boundary X'.boundary Y.boundary Y'.boundary
  tensorHom_mem := union_mem
  d_tensorHom g hf := boundary_union (K := K) (d := d) hf g
  tensorHom_id X Y := union_strips_refl K d X.boundary Y.boundary
  tensorHom_comp f' g _ hf hg' := comp_union (K := K) (d := d) f' g hf hg'
  associator X Y Z := stripsIso (.assoc X.boundary.1 Y.boundary.1 Z.boundary.1)
  associator_mem _ _ _ := ⟨strips_mem _, boundary_strips _⟩
  associator_naturality f g h := comp_union_assoc (K := K) (d := d) f g h
  braiding X Y := stripsIso (.swap X.boundary.1 Y.boundary.1)
  braiding_mem _ _ := ⟨strips_mem _, boundary_strips _⟩
  braiding_naturality hf hg := comp_union_swap (K := K) (d := d) hf hg
  pentagon W X Y Z := comp_strips_assoc K d W.boundary X.boundary Y.boundary Z.boundary
  hexagon X Y Z := comp_strips_assoc_swap K d X.boundary Y.boundary Z.boundary
  symmetry X Y := comp_strips_swap K d X.boundary Y.boundary

/-- Strips that keep every position are the identity. -/
theorem stripsIso_eq_eqToHom {X Y : ModuliChains K d L}
    (e : BoundaryIso X.boundary.1 Y.boundary.1) (hc : ∀ c, (e.closed c).val = c.val)
    (ho : ∀ o, (e.intervals o).val = o.val) : ∃ h : X = Y, (stripsIso e).hom = eqToHom h := by
  obtain ⟨α⟩ := X
  obtain ⟨β⟩ := Y
  obtain rfl : α = β := Subtype.ext (OpenClosed.boundary_eq e hc ho)
  refine ⟨rfl, ?_⟩
  obtain rfl : e = BoundaryIso.refl α.1 := BoundaryIso.ext_apply hc ho
  rfl

section Strict

attribute [local instance] unionStructure

theorem associator_eq_eqToHom (X Y Z : ModuliChains K d L) :
    ∃ h : tensorObj (R := K) (tensorObj (R := K) X Y) Z =
        tensorObj (R := K) X (tensorObj (R := K) Y Z),
      (associator (R := K) X Y Z).hom = eqToHom h :=
  stripsIso_eq_eqToHom (X := tensorObj (R := K) (tensorObj (R := K) X Y) Z)
    (Y := tensorObj (R := K) X (tensorObj (R := K) Y Z))
    (BoundaryIso.assoc X.boundary.1 Y.boundary.1 Z.boundary.1) (fun _ => rfl) fun _ => rfl

theorem unitLeft_eq_eqToHom (X : ModuliChains K d L) :
    ∃ h : tensorObj (R := K) ⟨OpenBoundary.empty L⟩ X = X,
      (stripsIso (X := tensorObj (R := K) ⟨OpenBoundary.empty L⟩ X) (Y := X)
        X.boundary.emptyUnion).hom = eqToHom h :=
  stripsIso_eq_eqToHom _ (fun _ => rfl) fun _ => rfl

theorem braiding_empty_eq_eqToHom (X : ModuliChains K d L) :
    ∃ h : tensorObj (R := K) X ⟨OpenBoundary.empty L⟩ =
        tensorObj (R := K) ⟨OpenBoundary.empty L⟩ X,
      (braiding (R := K) X ⟨OpenBoundary.empty L⟩).hom = eqToHom h :=
  stripsIso_eq_eqToHom (X := tensorObj (R := K) X ⟨OpenBoundary.empty L⟩)
    (Y := tensorObj (R := K) ⟨OpenBoundary.empty L⟩ X)
    (BoundaryIso.swap X.boundary.1 (OpenBoundary.empty L).1)
    (OpenClosed.swap_empty_val (K := K) (d := d) ⟨X.boundary.1⟩).1
    (OpenClosed.swap_empty_val (K := K) (d := d) ⟨X.boundary.1⟩).2

/-- The union of the empty surface with a surface is that surface. -/
theorem tensorHom_empty_left {X Y : ModuliChains K d L} (f : X ⟶ Y) :
    tensorHom (R := K) (𝟙 (⟨OpenBoundary.empty L⟩ : ModuliChains K d L)) f ≫
        eqToHom (unitLeft_eq_eqToHom Y).fst = eqToHom (unitLeft_eq_eqToHom X).fst ≫ f := by
  rw [← (unitLeft_eq_eqToHom Y).snd, ← (unitLeft_eq_eqToHom X).snd]
  exact comp_union_empty f

/-- The union of a surface with the empty surface is that surface. -/
theorem tensorHom_empty_right {X Y : ModuliChains K d L} (f : X ⟶ Y) :
    tensorHom (R := K) f (𝟙 (⟨OpenBoundary.empty L⟩ : ModuliChains K d L)) ≫
        eqToHom ((braiding_empty_eq_eqToHom Y).fst.trans (unitLeft_eq_eqToHom Y).fst) =
      eqToHom ((braiding_empty_eq_eqToHom X).fst.trans (unitLeft_eq_eqToHom X).fst) ≫ f := by
  induction f using DirectSum.Decomposition.inductionOn
      (ChainDGCategory.homDeg (R := K) X Y) with
  | zero => simp
  | @homogeneous p f =>
    have h := braiding_naturality (R := K) f.2
      (ChainDGCategory.id_mem (R := K) (⟨OpenBoundary.empty L⟩ : ModuliChains K d L))
    rw [mul_zero, Int.negOnePow_zero, one_smul, (braiding_empty_eq_eqToHom X).snd,
      (braiding_empty_eq_eqToHom Y).snd] at h
    rw [← eqToHom_trans (braiding_empty_eq_eqToHom Y).fst (unitLeft_eq_eqToHom Y).fst,
      ← Category.assoc, h, Category.assoc, tensorHom_empty_left, ← Category.assoc, eqToHom_trans]
  | add f g hf hg => simp only [map_add, LinearMap.add_apply, Preadditive.add_comp,
      Preadditive.comp_add, hf, hg]

end Strict

/-- The category of chains is symmetric monoidal under disjoint union of boundary types and of
surfaces, strictly so, with the empty boundary type as unit.

See more: costello-tcft-calabi-yau p.20
Convention: the source's union, with each determinant line of degree `e` rescaled by `(-1)^(e (e - 1) / 2)`, as in `category`; so the second surface comes first in the orientation. -/
instance disjointUnion : StrictUnitalDGSymmetricMonoidalCategory K (ModuliChains K d L) where
  toDGSymmetricMonoidalCategory := unionStructure
  tensor_assoc X Y Z := (associator_eq_eqToHom X Y Z).fst
  associator_eq X Y Z := (associator_eq_eqToHom X Y Z).snd
  unit := ⟨OpenBoundary.empty L⟩
  unit_tensor X := (unitLeft_eq_eqToHom X).fst
  tensor_unit X := (braiding_empty_eq_eqToHom X).fst.trans (unitLeft_eq_eqToHom X).fst
  unit_tensorHom f := tensorHom_empty_left f
  tensorHom_unit f := tensorHom_empty_right f
  braiding_unit X := (braiding_empty_eq_eqToHom X).snd

end StatementNotions.OpenModuli.ModuliChains

end
