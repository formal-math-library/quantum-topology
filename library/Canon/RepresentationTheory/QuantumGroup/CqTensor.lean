import Canon.RepresentationTheory.QuantumGroup.Forms
import Canon.RingTheory.HopfAlgebra.Representation.Rigid
import Canon.CategoryTheory.Monoidal.TensorCategory.GrCategory
import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.LinearAlgebra.Matrix.Cartan
import Mathlib.RingTheory.HopfAlgebra.GroupLike
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.RootsOfUnity.Complex


noncomputable section
open CategoryTheory MonoidalCategory
open scoped TensorProduct
universe u v

namespace QuantumGroup

variable {k : Type u} [Field k] {I : Type} (A : Matrix I I ℤ) (d : I → ℕ) (q : kˣ)

class UqAt.IsStandardHopf [HopfAlgebra k (UqAt A d q)] : Prop where
  algebra_eq : (Bialgebra.toAlgebra : Algebra k (UqAt A d q)) = RingQuot.instAlgebra _
  isGroupLikeElem_K (i : I) : letI : Algebra k (UqAt A d q) := Bialgebra.toAlgebra
    IsGroupLikeElem k (UqAt.gen A d q (.K i))
  isGroupLikeElem_Kinv (i : I) : letI : Algebra k (UqAt A d q) := Bialgebra.toAlgebra
    IsGroupLikeElem k (UqAt.gen A d q (.Kinv i))
  comul_E (i : I) : letI : Algebra k (UqAt A d q) := Bialgebra.toAlgebra
    Coalgebra.comul (R := k) (UqAt.gen A d q (.E i)) =
      UqAt.gen A d q (.E i) ⊗ₜ[k] 1 + UqAt.gen A d q (.K i) ⊗ₜ[k] UqAt.gen A d q (.E i)
  comul_F (i : I) : letI : Algebra k (UqAt A d q) := Bialgebra.toAlgebra
    Coalgebra.comul (R := k) (UqAt.gen A d q (.F i)) =
      UqAt.gen A d q (.F i) ⊗ₜ[k] UqAt.gen A d q (.Kinv i) + 1 ⊗ₜ[k] UqAt.gen A d q (.F i)
  counit_E (i : I) : letI : Algebra k (UqAt A d q) := Bialgebra.toAlgebra
    Coalgebra.counit (R := k) (UqAt.gen A d q (.E i)) = 0
  counit_F (i : I) : letI : Algebra k (UqAt A d q) := Bialgebra.toAlgebra
    Coalgebra.counit (R := k) (UqAt.gen A d q (.F i)) = 0

class IsMinimalSymmetriser : Prop where
  symm (i j : I) : (d i : ℤ) * A i j = d j * A j i
  pos (i : I) : 0 < d i
  minimal (d' : I → ℕ) (hpos : ∀ i, 0 < d' i) (hsymm : ∀ i j, (d' i : ℤ) * A i j = d' j * A j i)
    (i : I) : d i ≤ d' i

instance isMinimalSymmetriser_cartanA (n : ℕ) : IsMinimalSymmetriser (CartanMatrix.A n) 1 where
  symm i j := by rw [Pi.one_apply, Pi.one_apply, (CartanMatrix.A_isSymm n).apply i j]
  pos _ := Nat.one_pos
  minimal _ hpos _ i := hpos i

attribute [-instance] RingQuot.instAlgebra

section Hopf
variable [HopfAlgebra k (UqAt A d q)]

local notation "Rep" => @HopfAlgebra.FDRep k (UqAt A d q) _ _ Bialgebra.toAlgebra

def isTypeIRep : ObjectProperty Rep := fun X => ∀ x : X, x ∈ AddSubmonoid.closure
  {v : X | ∃ n : I → ℤ, ∀ i, X.ρ (UqAt.gen A d q (.K i)) v = (((q ^ d i) ^ n i : kˣ) : k) • v}

abbrev CqHopf [UqAt.IsStandardHopf A d q] [IsMinimalSymmetriser A d] : Type (u + 1) :=
  (isTypeIRep A d q).FullSubcategory

variable [UqAt.IsStandardHopf A d q]

instance isTypeIRep.isMonoidal : (isTypeIRep A d q).IsMonoidal where
  prop_unit x := AddSubmonoid.subset_closure ⟨0, fun i => by
    change (algebraMap k (Module.End k k) (Coalgebra.counit (R := k) (UqAt.gen A d q (.K i)))) x = _
    rw [(UqAt.IsStandardHopf.isGroupLikeElem_K (A := A) (d := d) (q := q) i).counit_eq_one]
    simp
    rfl⟩
  prop_tensor X Y hX hY t := by
    induction t using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | add s t hs ht => exact add_mem hs ht
    | tmul x y =>
      have hx := hX x
      induction hx using AddSubmonoid.closure_induction with
      | zero => rw [TensorProduct.zero_tmul]; exact zero_mem _
      | add x x' _ _ h h' => rw [TensorProduct.add_tmul]; exact add_mem h h'
      | mem x hx =>
        have hy := hY y
        induction hy using AddSubmonoid.closure_induction with
        | zero => rw [TensorProduct.tmul_zero]; exact zero_mem _
        | add y y' _ _ h h' => rw [TensorProduct.tmul_add]; exact add_mem h h'
        | mem y hy =>
          obtain ⟨n, hn⟩ := hx
          obtain ⟨m, hm⟩ := hy
          refine AddSubmonoid.subset_closure ⟨n + m, fun i => ?_⟩
          change Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (Algebra.TensorProduct.map
            X.ρ Y.ρ (Bialgebra.comulAlgHom k _ (UqAt.gen A d q (.K i)))) (x ⊗ₜ y) = _
          rw [Bialgebra.comulAlgHom_apply,
            (UqAt.IsStandardHopf.isGroupLikeElem_K (A := A) (d := d) (q := q) i).comul_eq_tmul_self,
            Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply,
            TensorProduct.AlgebraTensorModule.map_tmul, hn, hm, TensorProduct.smul_tmul_smul,
            Pi.add_apply, zpow_add, Units.val_mul]
          rfl

instance CqHopf.rightRigidCategory [IsMinimalSymmetriser A d] :
    RightRigidCategory (CqHopf A d q) where
  rightDual X :=
    have h : isTypeIRep A d q X.obj.dual := by
      classical
      have hinv (i : I) (v : X.obj) (c : kˣ) (hv : X.obj.ρ (UqAt.gen A d q (.K i)) v = (c : k) • v) :
          X.obj.ρ (UqAt.gen A d q (.Kinv i)) v = ((c⁻¹ : kˣ) : k) • v := by
        have h1 : UqAt.gen A d q (.Kinv i) * UqAt.gen A d q (.K i) = 1 := by
          simp only [UqAt.gen]
          rw [← map_mul, RingQuot.mkAlgHom_rel k (UqAt.Rel.Kinv_K i), map_one]
        calc X.obj.ρ (UqAt.gen A d q (.Kinv i)) v =
              ((c⁻¹ : kˣ) : k) • X.obj.ρ (UqAt.gen A d q (.Kinv i)) ((c : k) • v) := by
              rw [map_smul, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
          _ = ((c⁻¹ : kˣ) : k) • v := by
              rw [← hv, ← Module.End.mul_apply, ← map_mul, h1, map_one, Module.End.one_apply]
      have hS (i : I) : HopfAlgebra.antipode k (UqAt.gen A d q (.K i)) = UqAt.gen A d q (.Kinv i) := by
        have h1 : UqAt.gen A d q (.K i) * UqAt.gen A d q (.Kinv i) = 1 := by
          simp only [UqAt.gen]
          rw [← map_mul, RingQuot.mkAlgHom_rel k (UqAt.Rel.K_Kinv i), map_one]
        calc HopfAlgebra.antipode k (UqAt.gen A d q (.K i)) = HopfAlgebra.antipode k
              (UqAt.gen A d q (.K i)) * (UqAt.gen A d q (.K i) * UqAt.gen A d q (.Kinv i)) := by
              rw [h1, mul_one]
          _ = UqAt.gen A d q (.Kinv i) := by
              rw [← mul_assoc, (UqAt.IsStandardHopf.isGroupLikeElem_K (A := A) (d := d) (q := q)
                i).antipode_mul_cancel, one_mul]
      obtain ⟨b, hbs, hspan, hli⟩ := exists_linearIndependent k {v : X.obj | ∃ n : I → ℤ, ∀ i,
        X.obj.ρ (UqAt.gen A d q (.K i)) v = (((q ^ d i) ^ n i : kˣ) : k) • v}
      have htop : ⊤ ≤ Submodule.span k (Set.range ((↑) : b → X.obj)) := by
        rw [Subtype.range_coe, hspan]
        exact fun v _ => (AddSubmonoid.closure_le (S := (Submodule.span k _).toAddSubmonoid)).2
          Submodule.subset_span (X.property v)
      let e := Module.Basis.mk hli htop
      have hel : ∀ l, e l = (l : X.obj) := Module.Basis.mk_apply hli htop
      have := Module.Finite.finite_basis e
      have := Fintype.ofFinite b
      show ∀ φ : Module.Dual k X.obj, φ ∈ AddSubmonoid.closure {v : Module.Dual k X.obj |
        ∃ n : I → ℤ, ∀ i, (X.obj.ρ (HopfAlgebra.antipode k (UqAt.gen A d q (.K i)))).dualMap v =
          (((q ^ d i) ^ n i : kˣ) : k) • v}
      intro φ
      rw [← e.sum_dual_apply_smul_coord φ]
      refine sum_mem fun j _ => AddSubmonoid.subset_closure ?_
      obtain ⟨n, hn⟩ := hbs j.2
      refine ⟨-n, fun i => ?_⟩
      rw [map_smul, smul_comm]
      congr 1
      refine e.ext fun l => ?_
      obtain ⟨m, hm⟩ := hbs l.2
      rw [LinearMap.dualMap_apply, hS, hel, hinv i _ _ (hm i), map_smul, ← hel, LinearMap.smul_apply,
        Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, Pi.neg_apply,
        zpow_neg]
      split_ifs with hlj
      · subst hlj
        have h2 : (((q ^ d i) ^ m i : kˣ) : k) = (((q ^ d i) ^ n i : kˣ) : k) := by
          have := (hm i).symm.trans (hn i)
          rw [← sub_eq_zero, ← sub_smul, smul_eq_zero, sub_eq_zero] at this
          exact this.resolve_right (hli.ne_zero _)
        rw [Units.ext h2]
      · simp
    letI : ExactPairing ((isTypeIRep A d q).ι.obj X) ((isTypeIRep A d q).ι.obj ⟨X.obj.dual, h⟩) :=
      HopfAlgebra.FDRep.exactPairing X.obj
    letI := ExactPairing.ofFullyFaithful (isTypeIRep A d q).ι X ⟨X.obj.dual, h⟩
    ⟨⟨X.obj.dual, h⟩⟩

abbrev CqHopf.fiberFunctor [IsMinimalSymmetriser A d] : CqHopf A d q ⥤ ModuleCat.{u} k :=
  (isTypeIRep A d q).ι ⋙ HopfAlgebra.FDRep.forget k _

end Hopf

end QuantumGroup

namespace HopfAlgebra.FDRep

variable {k : Type u} {U : Type v} [Field k] [Ring U] [Bialgebra k U]

instance forgetMonoidal : (forget k U).Monoidal := Functor.CoreMonoidal.toMonoidal
  { εIso := Iso.refl _
    μIso _ _ := Iso.refl _
    μIso_hom_natural_left _ _ := ModuleCat.hom_ext <| TensorProduct.ext' fun _ _ => rfl
    μIso_hom_natural_right _ _ := ModuleCat.hom_ext <| TensorProduct.ext' fun _ _ => rfl
    associativity _ _ _ := ModuleCat.hom_ext <| TensorProduct.ext_threefold fun _ _ _ => rfl
    left_unitality _ := ModuleCat.hom_ext <| TensorProduct.ext' fun _ _ => rfl
    right_unitality _ := ModuleCat.hom_ext <| TensorProduct.ext' fun _ _ => rfl }

end HopfAlgebra.FDRep
