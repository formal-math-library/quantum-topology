import Canon.Topology.Category.CompactlyGenerated.SmashWH

universe u

namespace KTopStar.SmashWHSanity

open CategoryTheory MonoidalCategory KTop Topology

attribute [local instance] instMonoidal instBraided instSymmetric instMonoidalT instSymmetricT

/-- The empty k-space. -/
abbrev E0 : KTop.{u} := kify PEmpty.{u + 1}

/-- Row (b), empty case: the diagonal of the empty k-space is empty. -/
theorem diag_E0 : diag E0.{u} = ∅ :=
  Set.eq_empty_of_forall_notMem fun z _ ↦ PEmpty.elim (fromK (T := PEmpty.{u + 1}) (fromP z).1)

/-- Row (b), empty case: the criterion makes the empty k-space weak Hausdorff. -/
theorem wh_E0 : WeakHausdorffSpace.{u} E0.{u} :=
  wh_of_isClosed_diag _ (diag_E0.{u} ▸ isClosed_empty)

/-- Row (b), empty case, the other direction: its diagonal is closed. -/
theorem isClosed_diag_E0 : IsClosed (diag E0.{u}) :=
  (wh_iff_isClosed_diag E0.{u}).1 wh_E0

/-- Row (c): the criterion read forward: the diagonal of `S⁰` is closed in `k(S⁰ × S⁰)`. -/
theorem isClosed_diag_S0 : IsClosed (diag S0.{u}.right) :=
  (wh_iff_isClosed_diag _).1 isWH_S0

/-- Row (d): `S⁰ ∧ S⁰` is weak Hausdorff. -/
theorem isWH_S0_S0 : IsWH (smash S0.{u} S0.{u}) := smashWH _ _ isWH_S0 isWH_S0

/-- Row (d): `S⁰ ∧ (S⁰ ∧ S⁰)` is weak Hausdorff (the criterion on a smash of a smash). -/
theorem isWH_S0_S0_S0 : IsWH (smash S0.{u} (smash S0.{u} S0.{u})) :=
  smashWH _ _ isWH_S0 isWH_S0_S0

/-- Row (e), closed: at the instance, with no hypothesis, the tensor of `T` is the smash. -/
theorem tensorObj_closed (A B : TObj.{u}) : (A ⊗ B).obj = smash A.obj B.obj := rfl

/-- Row (e), closed: at the instance, the unit of `T` is `S⁰`. -/
theorem tensorUnit_closed : (𝟙_ TObj.{u}).obj = S0.{u} := rfl

/-- Row (e), closed: at the instance, `β [a, b] = [b, a]` in `T`. -/
theorem braid_closed (A B : TObj.{u}) (a : A.obj.right) (b : B.obj.right) :
    ap (β_ A B).hom.hom.right (smk a b) = smk b a := rfl

/-- Row (e), closed: `β ≫ β = 𝟙` in `T`, read from Mathlib's class. -/
theorem braid_symm_closed (A B : TObj.{u}) : (β_ A B).hom ≫ (β_ B A).hom = 𝟙 (A ⊗ B) :=
  SymmetricCategory.symmetry A B

/-- Row (e), closed: at the instance, `λ [1, a] = a` in `T`, at `A = S⁰` and `a = 1`. -/
theorem lunit_closed : ap (λ_ (𝟙_ TObj.{u})).hom.hom.right (smk s0one s0one) = s0one := rfl

end KTopStar.SmashWHSanity

