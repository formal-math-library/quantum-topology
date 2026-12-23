import Canon.RepresentationTheory.Soergel.Diagrammatic.Basic
import Canon.RepresentationTheory.Soergel.Demazure
import Canon.RepresentationTheory.Soergel.Bimodule
import Canon.GroupTheory.Coxeter.Bruhat
import Mathlib.CategoryTheory.Quotient.Linear
import Mathlib.CategoryTheory.Quotient.Preadditive
import Mathlib.GroupTheory.Coxeter.Length


universe w

open Module CategoryTheory MonoidalCategory
open scoped TensorProduct
open CoxeterSystem (braidWord)

namespace CoxeterMatrix.Realization

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h] [Module k h]
  [Module.Free k h] [Module.Finite k h] (P : M.Realization k h) {W : Type*} [Group W]
  (cs : CoxeterSystem M W)

local notation "𝓡" => SymmetricAlgebra k (Dual k h)

noncomputable def bottSamelsonGrading (x : List B) (i : ℤ) : AddSubgroup (P.BottSamelson cs x) :=
  AddSubgroup.closure {b | ∃ (f : Fin (x.length + 1) → 𝓡) (n : Fin (x.length + 1) → ℕ),
    (∀ j, f j ∈ LinearMap.range (SymmetricAlgebra.ι k (Dual k h)) ^ n j) ∧
    2 * (∑ j, (n j : ℤ)) - x.length = i ∧
    b = Ideal.Quotient.mk (P.bottSamelsonIdeal cs x) (PiTensorProduct.tprod k f)}

abbrev braidBottSamelson (s r : B) : Type _ := P.BottSamelson cs (braidWord M r s).reverse

structure BottSamelsonSum (_P : M.Realization k h) (_cs : CoxeterSystem M W) where
  ι : Type
  [fintype : Fintype ι]
  word : ι → List B
  shift : ι → ℤ

attribute [instance] BottSamelsonSum.fintype

namespace BottSamelsonSum

variable {P cs}

abbrev Carrier (X : P.BottSamelsonSum cs) : Type _ := ∀ a, P.BottSamelson cs (X.word a)

noncomputable def grading (X : P.BottSamelsonSum cs) (i : ℤ) : AddSubgroup X.Carrier :=
  AddSubgroup.pi Set.univ fun a ↦ P.bottSamelsonGrading cs (X.word a) (i + X.shift a)

noncomputable instance category : Category (P.BottSamelsonSum cs) where
  Hom X Y := {f : X.Carrier →ₗ[𝓡 ⊗[k] 𝓡] Y.Carrier // ∀ i, ∀ m ∈ X.grading i, f m ∈ Y.grading i}
  id _ := ⟨LinearMap.id, fun _ _ hm ↦ hm⟩
  comp f g := ⟨g.1 ∘ₗ f.1, fun i _ hm ↦ g.2 i _ (f.2 i _ hm)⟩
  id_comp f := Subtype.ext (LinearMap.comp_id f.1)
  comp_id f := Subtype.ext (LinearMap.id_comp f.1)
  assoc f g h := Subtype.ext (LinearMap.comp_assoc f.1 g.1 h.1).symm

def homAddSubgroup (X Y : P.BottSamelsonSum cs) :
    AddSubgroup (X.Carrier →ₗ[𝓡 ⊗[k] 𝓡] Y.Carrier) where
  carrier := {f | ∀ i, ∀ m ∈ X.grading i, f m ∈ Y.grading i}
  add_mem' hf hg i m hm := add_mem (hf i m hm) (hg i m hm)
  zero_mem' _ _ _ := zero_mem _
  neg_mem' hf i m hm := neg_mem (hf i m hm)

noncomputable instance preadditive : Preadditive (P.BottSamelsonSum cs) where
  homGroup X Y := inferInstanceAs (AddCommGroup (homAddSubgroup X Y))
  add_comp _ _ _ f f' g := Subtype.ext (LinearMap.comp_add f.1 f'.1 g.1)
  comp_add _ _ _ f g g' := Subtype.ext (LinearMap.add_comp f.1 g'.1 g.1)

noncomputable instance linear : Linear k (P.BottSamelsonSum cs) := by
  have hsmul (x : List B) (i : ℤ) (c : k) (b : P.BottSamelson cs x)
      (hb : b ∈ P.bottSamelsonGrading cs x i) :
      algebraMap k (𝓡 ⊗[k] 𝓡) c • b ∈ P.bottSamelsonGrading cs x i := by
    induction hb using AddSubgroup.closure_induction with
    | mem b hb =>
      obtain ⟨f, n, hf, hn, rfl⟩ := hb
      refine AddSubgroup.subset_closure
        ⟨(Pi.mulSingle 0 (algebraMap k 𝓡 c) : Fin (x.length + 1) → 𝓡) * f, n, fun j ↦ ?_, hn, ?_⟩
      · have h1 : (Pi.mulSingle 0 (algebraMap k 𝓡 c) : Fin (x.length + 1) → 𝓡) j ∈
            LinearMap.range (SymmetricAlgebra.ι k (Dual k h)) ^ 0 := by
          rw [pow_zero, Submodule.mem_one]
          rcases eq_or_ne j 0 with rfl | hj
          · exact ⟨c, by rw [Pi.mulSingle_eq_same]⟩
          · exact ⟨1, by rw [map_one, Pi.mulSingle_eq_of_ne hj]⟩
        have h2 := Submodule.mul_mem_mul h1 (hf j)
        rwa [← pow_add, zero_add] at h2
      · change Ideal.Quotient.mk _ (Algebra.TensorProduct.productMap _ _
          (algebraMap k (𝓡 ⊗[k] 𝓡) c)) * _ = _
        rw [AlgHom.commutes, PiTensorProduct.algebraMap_apply _ 0, ← map_mul,
          PiTensorProduct.tprod_mul_tprod]
    | zero => rw [smul_zero]; exact zero_mem _
    | add _ _ _ _ h₁ h₂ => rw [smul_add]; exact add_mem h₁ h₂
    | neg _ _ h => rw [smul_neg]; exact neg_mem h
  have hpi (Z : P.BottSamelsonSum cs) (i : ℤ) (c : k) (y : Z.Carrier) (hy : y ∈ Z.grading i) :
      algebraMap k (𝓡 ⊗[k] 𝓡) c • y ∈ Z.grading i := by
    rw [grading, AddSubgroup.mem_pi] at hy ⊢
    exact fun a ha ↦ hsmul _ _ c _ (hy a ha)
  exact
    { homModule X Y :=
        { smul c f := ⟨algebraMap k (𝓡 ⊗[k] 𝓡) c • f.1, fun i m hm ↦ hpi Y i c _ (f.2 i m hm)⟩
          one_smul f := Subtype.ext <| LinearMap.ext fun m ↦ by
            change algebraMap k (𝓡 ⊗[k] 𝓡) 1 • f.1 m = f.1 m; rw [map_one, one_smul]
          mul_smul a b f := Subtype.ext <| LinearMap.ext fun m ↦ by
            change algebraMap k (𝓡 ⊗[k] 𝓡) (a * b) • f.1 m =
              algebraMap k (𝓡 ⊗[k] 𝓡) a • algebraMap k (𝓡 ⊗[k] 𝓡) b • f.1 m
            rw [map_mul]
            exact funext fun i ↦ mul_smul (algebraMap k (𝓡 ⊗[k] 𝓡) a) (algebraMap k _ b) (f.1 m i)
          smul_zero a :=
            Subtype.ext <| LinearMap.ext fun _ ↦ smul_zero (algebraMap k (𝓡 ⊗[k] 𝓡) a)
          smul_add a f g := Subtype.ext <| LinearMap.ext fun m ↦
            smul_add (algebraMap k (𝓡 ⊗[k] 𝓡) a) (f.1 m) (g.1 m)
          add_smul a b f := Subtype.ext <| LinearMap.ext fun m ↦ by
            change algebraMap k (𝓡 ⊗[k] 𝓡) (a + b) • f.1 m =
              algebraMap k (𝓡 ⊗[k] 𝓡) a • f.1 m + algebraMap k (𝓡 ⊗[k] 𝓡) b • f.1 m
            rw [map_add, add_smul]
          zero_smul f := Subtype.ext <| LinearMap.ext fun m ↦ by
            change algebraMap k (𝓡 ⊗[k] 𝓡) 0 • f.1 m = 0; rw [map_zero]
            exact funext fun i ↦ zero_smul (𝓡 ⊗[k] 𝓡) (f.1 m i) }
      smul_comp _ _ _ c f g := Subtype.ext (LinearMap.ext fun _ ↦ map_smul g.1 _ _)
      comp_smul _ _ _ f c g := Subtype.ext (LinearMap.ext fun _ ↦ rfl) }

end BottSamelsonSum

noncomputable def intersectionForm (x : List B) :
    P.BottSamelson cs x →+ P.BottSamelson cs x →+ 𝓡 :=
  AddMonoidHom.mul.compr₂ (P.bottSamelsonTraceQuot cs x)

noncomputable def intersectionFormBar (x : List B) :
    P.BottSamelson cs x →+ P.BottSamelson cs x →+ k :=
  (P.intersectionForm cs x).compr₂ SymmetricAlgebra.algebraMapInv.toRingHom.toAddMonoidHom

noncomputable def rescaledIntersectionForm {ι : Type*} [Fintype ι] (x : ι → List B) (c : ι → k) :
    (∀ a, P.BottSamelson cs (x a)) →+ (∀ a, P.BottSamelson cs (x a)) →+ 𝓡 :=
  ∑ a, c a • ((P.intersectionForm cs (x a)).comp (Pi.evalAddMonoidHom _ a)).compl₂
    (Pi.evalAddMonoidHom _ a)

noncomputable def rescalingFactor (ρ : Dual k h) (x : List B) (i : Fin x.length) : k :=
  ρ (P.representation cs (cs.wordProd (x.take i)) (P.coroot x[i]))

noncomputable def rescaledFormSum (ρ : Dual k h) (x : List B) :
    (∀ i : Fin x.length, P.BottSamelson cs (x.eraseIdx i)) →+
      (∀ i : Fin x.length, P.BottSamelson cs (x.eraseIdx i)) →+ 𝓡 :=
  P.rescaledIntersectionForm cs (fun i : Fin x.length ↦ x.eraseIdx i) (P.rescalingFactor cs ρ x)

theorem isBruhatIdeal_compl_ge (x : W) : cs.IsBruhatIdeal {y | cs.BruhatLE x y}ᶜ :=
  fun _ _ hzy hy hxz ↦ hy (Relation.ReflTransGen.trans hxz hzy)

namespace DiagrammaticHeckeModel

variable {P cs} (D : P.DiagrammaticHeckeModel.{_, w} cs)

def cellularIdeal (I : Set W) (_hI : cs.IsBruhatIdeal I) (X Y : D.C) : Submodule k (X ⟶ Y) :=
  Submodule.span k {φ | ∃ y : List B, cs.IsReduced y ∧ cs.wordProd y ∈ I ∧
    ∃ (a : X ⟶ (y.map D.gens.obj).foldr (· ⊗ ·) (𝟙_ D.C)) (b : _ ⟶ Y), φ = a ≫ b}

def cellRel (J : Set W) (hJ : cs.IsBruhatIdeal Jᶜ) : HomRel D.C :=
  fun X Y f g ↦ f - g ∈ D.cellularIdeal Jᶜ hJ X Y

abbrev CellQuotient (J : Set W) (hJ : cs.IsBruhatIdeal Jᶜ) : Type w :=
  CategoryTheory.Quotient (D.cellRel J hJ)

instance instCongruenceCCellRel (J : Set W) (hJ : cs.IsBruhatIdeal Jᶜ) :
    Congruence (D.cellRel J hJ) where
  equivalence :=
    { refl := fun f ↦ by change f - f ∈ D.cellularIdeal Jᶜ hJ _ _; rw [sub_self]; exact zero_mem _
      symm := fun {f g} hfg ↦ by
        change g - f ∈ D.cellularIdeal Jᶜ hJ _ _; rw [← neg_sub]; exact neg_mem hfg
      trans := fun {f g e} h₁ h₂ ↦ by
        change f - e ∈ D.cellularIdeal Jᶜ hJ _ _
        rw [← sub_add_sub_cancel f g e]; exact add_mem h₁ h₂ }
  comp_left {_ _ _} f {g g'} hg := by
    change f ≫ g - f ≫ g' ∈ D.cellularIdeal Jᶜ hJ _ _
    rw [← Preadditive.comp_sub]
    refine (Submodule.span_le.mpr ?_ : D.cellularIdeal Jᶜ hJ _ _ ≤
      (D.cellularIdeal Jᶜ hJ _ _).comap (Linear.leftComp k _ f)) hg
    rintro _ ⟨y, hy, hyJ, a, b, rfl⟩
    exact Submodule.subset_span ⟨y, hy, hyJ, f ≫ a, b, (Category.assoc _ _ _).symm⟩
  comp_right {_ _ _} {f f'} g hf := by
    change f ≫ g - f' ≫ g ∈ D.cellularIdeal Jᶜ hJ _ _
    rw [← Preadditive.sub_comp]
    refine (Submodule.span_le.mpr ?_ : D.cellularIdeal Jᶜ hJ _ _ ≤
      (D.cellularIdeal Jᶜ hJ _ _).comap (Linear.rightComp k _ g)) hf
    rintro _ ⟨y, hy, hyJ, a, b, rfl⟩
    exact Submodule.subset_span ⟨y, hy, hyJ, a, b ≫ g, Category.assoc _ _ _⟩

instance instPreadditiveCellQuotient (J : Set W) (hJ : cs.IsBruhatIdeal Jᶜ) :
    Preadditive (D.CellQuotient J hJ) :=
  Quotient.preadditive (D.cellRel J hJ) fun _ _ f₁ f₂ g₁ g₂ hf hg ↦ by
    change f₁ + g₁ - (f₂ + g₂) ∈ D.cellularIdeal Jᶜ hJ _ _
    rw [add_sub_add_comm]; exact add_mem hf hg

noncomputable instance instLinearCellQuotient (J : Set W) (hJ : cs.IsBruhatIdeal Jᶜ) :
    Linear k (D.CellQuotient J hJ) :=
  haveI : (Quotient.functor (D.cellRel J hJ)).Additive := { map_add := rfl }
  Quotient.linear k (D.cellRel J hJ) fun c _ _ f₁ f₂ hf ↦ by
    change c • f₁ - c • f₂ ∈ D.cellularIdeal Jᶜ hJ _ _
    rw [← smul_sub]; exact Submodule.smul_mem _ c hf

abbrev QuotientGE (x : W) : Type w :=
  D.CellQuotient {y | cs.BruhatLE x y} (isBruhatIdeal_compl_ge cs x)

end DiagrammaticHeckeModel

end CoxeterMatrix.Realization
