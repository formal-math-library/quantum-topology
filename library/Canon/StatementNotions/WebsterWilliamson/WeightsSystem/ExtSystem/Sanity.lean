import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.ConstantDual
import Canon.Lemmas.StatementNotions.WebsterWilliamson.SystemHom.DerivedHom
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Twist
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.TwistSystem

/-!
# Tests of the sheaves `Ext^j(K, L)` on a quotient stack

* For constant sheaves `K` of rank one, they are the twisted cohomology sheaves of `L`, as functors
  of `L`.
* Between two constant sheaves of rank one there are only maps in degree zero.
* Distinguished triangles give exact sequences in both arguments.
* Shifts of `K` and `L` change the degree.
* The Weil sheaves are equivalent to the sheaves of modules on the site of the charts, and there the
  sheaves `Ext^j(K, L)` are the sheaves `WebsterWilliamson.extSheaf`.
* They are the cohomology sheaves of the complex `RHom(K, L)`, naturally in `K` and `L`.
-/

namespace WebsterWilliamson.Weil.extSystem.Sanity

open CategoryTheory DerivedCategory Limits Opposite Pretriangulated QuotientStack
  StatementNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

/-- For the constant sheaf `K` of rank one on which the Frobenius automorphism acts by a unit `u`,
the functor `Ext^j(K, L)` of `L` is the cohomology in degree `j`, twisted by the inverse of `u`. -/
theorem nonempty_extSystem_constant_iso (u : Rˣ) (j : ℤ) :
    Nonempty ((extSystem S F R j).obj (op ((Plus.singleFunctor _ 0).obj
        (constantSystem S F (scalarAut (constantValues R) u)))) ≅
      Plus.homologyFunctor _ j ⋙ unitTwist S F u⁻¹) := by
  let T := toSystem S F R
  let T' := T.inv.rightDerivedFunctorPlus
  let K := locallyConstantSheaf F (S := S) (constantValues R) (scalarAut _ u) ∅
  let e₁ : (Plus.singleFunctor _ 0).obj K ≅
      T'.obj ((Plus.singleFunctor _ 0).obj (constantSystem S F (scalarAut (constantValues R) u))) :=
    (derivedInverseIso S F R).symm.app _ ≪≫
      T'.mapIso ((singlePlusIso T).app K ≪≫ (Plus.singleFunctor _ 0).mapIso (toSystemConstantIso _))
  obtain ⟨e₂⟩ := nonempty_sheafMaps_constantValues_iso (S := S) (F := F) u
  let e₃ : (extSheaf _ R j).obj (op (T'.obj ((Plus.singleFunctor _ 0).obj
      (constantSystem S F (scalarAut (constantValues R) u))))) ≅
        Plus.homologyFunctor _ j ⋙ Charts.unitTwist S F u⁻¹ :=
    (extSheaf _ R j).mapIso e₁.op ≪≫ Functor.isoWhiskerLeft (shiftFunctor _ j) e₂ ≪≫
      Functor.isoWhiskerRight ((Plus.homologyFunctor (Charts.WeilSheaf S F R) 0).shiftIso j 0 j
        (add_zero j)) (Charts.unitTwist S F u⁻¹)
  exact ⟨Functor.isoWhiskerLeft T' (Functor.isoWhiskerRight e₃ T ≪≫
      Functor.isoWhiskerLeft (Plus.homologyFunctor _ j) (toSystemTwistIso u⁻¹)) ≪≫
    Functor.isoWhiskerRight (homologyExactIso T.inv j) (T ⋙ unitTwist S F u⁻¹) ≪≫
      Functor.isoWhiskerLeft (Plus.homologyFunctor _ j)
        (Functor.isoWhiskerRight T.asEquivalence.counitIso (unitTwist S F u⁻¹))⟩

/-- For constant sheaves of rank one on which the Frobenius automorphism acts by `u` and `v`, the
sheaf `Ext^0` is the constant sheaf on which it acts by `v / u`. -/
theorem nonempty_extSystem_zero_iso (u v : Rˣ) :
    Nonempty (((extSystem S F R 0).obj (op ((Plus.singleFunctor _ 0).obj
        (constantSystem S F (scalarAut (constantValues R) u))))).obj ((Plus.singleFunctor _ 0).obj
          (constantSystem S F (scalarAut (constantValues R) v))) ≅
      constantSystem S F (scalarAut (constantValues R) (v / u))) := by
  obtain ⟨e⟩ := nonempty_extSystem_constant_iso (S := S) (F := F) u 0
  exact ⟨e.app _ ≪≫ (unitTwist S F u⁻¹).mapIso ((singleFunctorCompHomologyFunctorIso _ 0).app _) ≪≫
    constantSystemTwistIso S F _ (div_eq_inv_mul v u).symm⟩

/-- The sheaves `Ext^j` of constant sheaves of rank one are zero for `j ≠ 0`. -/
theorem isZero_extSystem {u v : Rˣ} {j : ℤ} (hj : j ≠ 0) :
    IsZero (((extSystem S F R j).obj (op ((Plus.singleFunctor _ 0).obj
      (constantSystem S F (scalarAut (constantValues R) u))))).obj ((Plus.singleFunctor _ 0).obj
        (constantSystem S F (scalarAut (constantValues R) v)))) := by
  obtain ⟨e⟩ := nonempty_extSystem_constant_iso (S := S) (F := F) u j
  refine ((unitTwist S F u⁻¹).map_isZero ?_).of_iso (e.app _)
  obtain hj | hj := hj.lt_or_gt
  · exact Plus.isZero_homology_of_isGE _ 0 j hj
  · exact Plus.isZero_homology_of_isLE _ 0 j hj

/-- A distinguished triangle gives exact sequences for a complex `L`. -/
theorem exact_extSystem (L : Plus (WeilSystem S F R)) (j : ℤ)
    {T : Triangle (Plus (WeilSystem S F R))} (hT : T ∈ distTriang _) :
    ∃ w, (ShortComplex.mk (((extSystem S F R j).map T.mor₂.op).app L)
      (((extSystem S F R j).map T.mor₁.op).app L) w).Exact :=
  ⟨_, (((extSystem S F R j).flip.obj L).rightOp.map_distinguished_exact T hT).unop⟩

section

variable {D D' A B : Type*} [Category* D] [Category* D'] [Category* A] [Category* B] [Preadditive D]
  [Preadditive D'] [HasZeroObject D] [HasZeroObject D'] [HasShift D ℤ] [HasShift D' ℤ]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor D' n).Additive] [Pretriangulated D] [Pretriangulated D']
  [Abelian A] [Abelian B]

theorem isHomological_comp_exact (T : D' ⥤ D) [T.CommShift ℤ] [T.IsTriangulated] {H : D ⥤ A}
    (hH : H.IsHomological) (G : A ⥤ B) [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] : ((T ⋙ H) ⋙ G).IsHomological where
  exact X hX := ((T ⋙ H).map_distinguished_exact X hX).map G

end

attribute [local instance] Functor.rightDerivedPlusCommShift in
/-- A distinguished triangle gives exact sequences for a complex `K`. -/
theorem isHomological_extSystem_obj (K : Plus (WeilSystem S F R)) (j : ℤ) :
    ((extSystem S F R j).obj (op K)).IsHomological :=
  have : (toSystem S F R).inv.rightDerivedFunctorPlus.IsTriangulated :=
    Functor.isTriangulated_rightDerivedFunctorPlus _
  isHomological_comp_exact _ (isHomological_extSheaf _ _ _) _

/-- A shift of `K` by `a` lowers the degree by `a`. -/
theorem nonempty_extSystem_shift_iso (K L : Plus (WeilSystem S F R)) {a i j : ℤ} (h : i + a = j) :
    Nonempty (((extSystem S F R j).obj (op (K⟦a⟧))).obj L ≅
      ((extSystem S F R i).obj (op K)).obj L) := by
  obtain ⟨e⟩ := nonempty_shift_extSystem_iso (L := L) h
  exact ⟨e.app (op K)⟩

/-- The Weil sheaves on a quotient stack are equivalent to the sheaves of modules on the site of its
charts. -/
theorem isEquivalence_toSystem : (toSystem S F R).IsEquivalence :=
  inferInstance

/-- The sections of a sheaf on the site of the charts are those of its projective system. -/
theorem toSystem_obj_sections (K : Charts.WeilSheaf S F R) (p : LisseEtale S F) (i : ℕ) :
    (((toSystem S F R).obj K).obj.a.obj (op i)).obj.obj (op p) = K.obj.obj (op (p.toChart i)) :=
  rfl

/-- The sheaves `Ext^j(K, L)` for complexes of sheaves on the site of the charts. -/
theorem nonempty_extSystem_charts_iso (K L : Plus (Charts.WeilSheaf S F R)) (j : ℤ) :
    Nonempty (((extSystem S F R j).obj (op ((toSystem S F R).mapDerivedPlus.obj K))).obj
        ((toSystem S F R).mapDerivedPlus.obj L) ≅
      (toSystem S F R).obj (((extSheaf _ R j).obj (op K)).obj L)) := by
  obtain ⟨e⟩ := nonempty_toSystem_extSystem_iso (j := j)
    (Iso.refl ((toSystem S F R).mapDerivedPlus.obj L))
  exact ⟨e.app (op K)⟩

/-- The sheaves `Ext^j(K, L)` are the cohomology sheaves of the complex `RHom(K, L)`, the right
derived functor of the complex `Hom(K, L)` of the sheaves of maps, naturally in `K` and `L`. -/
theorem nonempty_homology_derivedHomSystem_iso (j : ℤ) :
    Nonempty (derivedHomSystem S F R ⋙ DerivedCategory.homologyFunctor _ j ≅
      Functor.uncurry.obj (extSystem S F R j)) :=
  nonempty_derivedHomSystem_homology_iso S F R j

end WebsterWilliamson.Weil.extSystem.Sanity
