import Canon.Lemmas.InvariantTheory.Comodule.Construction
import Canon.Published3.CharacterStack.EquivariantModule
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Tests for equivariant modules

* Over a point with the trivial action the equivariant modules are the representations.
* The algebra itself is an equivariant module exactly when its coaction is a map of algebras.
* On a group with two elements that acts on itself, no equivariant module has the trivial
  representation of dimension one.
* A map of representations need not be a map of equivariant modules.
-/

namespace Published3.EquivariantModuleSanity

open CategoryTheory TensorProduct

universe u

variable {k H A : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing A] [Algebra k A]

/-- A representation as an equivariant module over an algebra with the trivial action, concentrated
at a point. -/
noncomputable def ofComod (x : A →ₐ[k] k) (V : Comod.{u, u, u} k H) :
    EquivariantModule (RightComodule.trivialAlgebra k H A) :=
  letI := Module.compHom V x.toRingHom
  haveI : IsScalarTower k A V := ⟨fun c a v => by
    change x (c • a) • v = c • x a • v
    rw [map_smul, smul_assoc]⟩
  { comod := V
    coact_smul := fun a m => by
      have h (z : V ⊗[k] H) : x a • z = RightComodule.tensorAct H V (a ⊗ₜ 1) z := by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul v h =>
          rw [RightComodule.tensorAct_tmul, one_mul]
          rfl
        | add y z hy hz => rw [smul_add, map_add, hy, hz]
      exact (map_smul V.coact (x a) m).trans (h _) }

/-- Over a point with the trivial action the equivariant modules are the representations. -/
theorem isEquivalence_forget (x : A ≃ₐ[k] k) :
    (EquivariantModule.forget (RightComodule.trivialAlgebra k H A)).IsEquivalence where
  faithful := ⟨fun {M N f g} h => by
    obtain ⟨f, hf⟩ := f
    obtain ⟨g, hg⟩ := g
    have h1 : f = g := LinearMap.ext fun m =>
      LinearMap.congr_fun (congrArg Comod.Hom.toLinearMap h) m
    subst h1
    rfl⟩
  full := ⟨fun {M N} (f : M.comod ⟶ N.comod) => ⟨⟨{ Comod.Hom.toLinearMap f with
    map_smul' := fun a m => by
      obtain ⟨c, rfl⟩ := x.symm.surjective a
      rw [show x.symm c = algebraMap k A c from x.symm.commutes c, algebraMap_smul,
        RingHom.id_apply,
        algebraMap_smul]
      exact map_smul (Comod.Hom.toLinearMap f) c m }, f.2⟩, rfl⟩⟩
  essSurj := ⟨fun V => ⟨ofComod x.toAlgHom V, ⟨Iso.refl _⟩⟩⟩

/-- All representations of a group with two elements are equivariant modules over a point. -/
theorem essSurj_forget_point : (EquivariantModule.forget
    (RightComodule.trivialAlgebra ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) ℚ)).EssSurj :=
  (isEquivalence_forget AlgEquiv.refl).essSurj

/-- A coaction that preserves products preserves one. -/
theorem coact_one_of_mul (P : RightComodule k H A)
    (hP : ∀ a b, P.coact (a * b) = P.coact a * P.coact b) : P.coact 1 = 1 := by
  let T : A ⊗[k] H →ₗ[k] A ⊗[k] H := TensorProduct.lift
    ((LinearMap.mul k (A ⊗[k] H)).compl₁₂ P.coact
      (TensorProduct.mk k A H 1 ∘ₗ HopfAlgebra.antipode k))
  have hT (z : A ⊗[k] H) : T z * P.coact 1 = T z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a h =>
      change P.coact a * (1 ⊗ₜ HopfAlgebra.antipode k h) * P.coact 1 =
        P.coact a * (1 ⊗ₜ HopfAlgebra.antipode k h)
      rw [mul_right_comm, ← hP, mul_one]
    | add y z hy hz => rw [map_add, add_mul, hy, hz]
  let L : A ⊗[k] (H ⊗[k] H) →ₗ[k] A ⊗[k] H :=
    (LinearMap.mul' k H ∘ₗ (HopfAlgebra.antipode k).lTensor H).lTensor A
  have hL (z : A ⊗[k] H) : L (TensorProduct.assoc k A H H (P.coact.rTensor H z)) = T z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a h =>
      change L (TensorProduct.assoc k A H H (P.coact a ⊗ₜ h)) =
        P.coact a * (1 ⊗ₜ HopfAlgebra.antipode k h)
      induction P.coact a using TensorProduct.induction_on with
      | zero => simp
      | tmul b c => simp [L]
      | add y z hy hz => rw [add_tmul, map_add, map_add, hy, hz, add_mul]
    | add y z hy hz => rw [map_add, map_add, map_add, map_add, hy, hz]
  have h1 : T (P.coact 1) = 1 := by
    rw [← hL, RightComodule.assoc_rTensor_coact, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
      LinearMap.comp_assoc, HopfAlgebra.mul_antipode_lTensor_comul, LinearMap.lTensor_comp,
      LinearMap.comp_apply]
    have h2 : (Coalgebra.counit (R := k) (A := H)).lTensor A (P.coact 1) = 1 ⊗ₜ 1 :=
      (TensorProduct.rid k A).injective ((P.rid_lTensor_counit_coact 1).trans (by simp))
    rw [h2]
    simp [Algebra.TensorProduct.one_def]
  rw [← one_mul (P.coact 1), ← h1, hT, h1]

/-- The algebra itself is an equivariant module when its coaction is a map of algebras. -/
theorem isAlgebraCoaction_iff (P : RightComodule k H A) : P.IsAlgebraCoaction ↔
    ∃ (M : EquivariantModule P) (e : A ≃ₗ[A] M.comod.carrier), ∀ a,
      M.comod.coact (e a) = (e.toLinearMap.restrictScalars k).rTensor H (P.coact a) := by
  have hact (y z : A ⊗[k] H) : RightComodule.tensorAct H A y z = y * z := by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a h =>
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul b g => simp
      | add y z hy hz => rw [map_add, hy, hz, mul_add]
    | add x y hx hy => rw [map_add, LinearMap.add_apply, hx, hy, add_mul]
  constructor
  · intro hP
    refine ⟨{ comod := { carrier := A
                         coact := P.coact
                         coassoc := P.coassoc
                         counit := LinearMap.ext fun a => (TensorProduct.rid k A).injective
                          ((P.rid_lTensor_counit_coact a).trans (by simp)) }
              module := (inferInstance : Module A A)
              tower := (inferInstance : IsScalarTower k A A)
              coact_smul := fun a m => (hP.coact_mul a m).trans (hact _ _).symm },
      LinearEquiv.refl A A, fun a => ?_⟩
    exact (LinearMap.congr_fun (LinearMap.rTensor_id H A) (P.coact a)).symm
  · rintro ⟨M, e, he⟩
    have hinj : Function.Injective ((e.toLinearMap.restrictScalars k).rTensor H) :=
      Module.Flat.rTensor_preserves_injective_linearMap _ e.injective
    have h (a b : A) : P.coact (a * b) = P.coact a * P.coact b := hinj (by
      rw [← he, ← hact, RightComodule.rTensor_tensorAct, ← he, ← M.coact_smul, ← map_smul,
        smul_eq_mul])
    exact ⟨coact_one_of_mul P h, h⟩

/-- On a group with two elements that acts on itself, no equivariant module has the trivial
representation of dimension one. -/
theorem not_essSurj_forget_self : ¬ (EquivariantModule.forget
    (RightComodule.self ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))))).EssSurj := by
  intro h
  obtain ⟨M, ⟨i⟩⟩ := h.mem_essImage (Comod.unitObj ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))))
  let j : Comod.unitObj ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) ⟶ M.comod := i.inv
  let p : M.comod ⟶ Comod.unitObj ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) := i.hom
  have hjp (m : M.comod) : Comod.Hom.toLinearMap j (Comod.Hom.toLinearMap p m) = m :=
    LinearMap.congr_fun (congrArg Comod.Hom.toLinearMap i.hom_inv_id) m
  have hpj (c : ℚ) : Comod.Hom.toLinearMap p (Comod.Hom.toLinearMap j c) = c :=
    LinearMap.congr_fun (congrArg Comod.Hom.toLinearMap i.inv_hom_id) c
  have hM (m : M.comod) : M.comod.coact m = m ⊗ₜ 1 := by
    rw [← hjp m, Comod.Hom.comm_apply, Comod.unitObj_coact_apply, LinearMap.rTensor_tmul]
  let T : MonoidAlgebra ℚ (Multiplicative (ZMod 2)) := MonoidAlgebra.of _ _ (Multiplicative.ofAdd 1)
  have hT : T * T = 1 := (map_mul _ _ _).symm.trans (map_one _)
  have hc : (RightComodule.self ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))).coact T =
      T ⊗ₜ T := by
    simp [RightComodule.self, T]
  have h0 (m : M.comod) : T • m = 0 := by
    have h1 := M.coact_smul T m
    rw [hM, hM, hc, RightComodule.tensorAct_tmul, mul_one, ← sub_eq_zero, ← tmul_sub] at h1
    have h2 : (1 : MonoidAlgebra ℚ (Multiplicative (ZMod 2))) - T ≠ 0 := fun h2 =>
      absurd (MonoidAlgebra.of_injective ((map_one _).trans (sub_eq_zero.1 h2))) (by decide)
    obtain ⟨φ, hφ⟩ := not_forall.1 fun h3 => h2 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 h3)
    have h3 := congrArg (fun z => TensorProduct.rid ℚ _ (φ.lTensor _ z)) h1
    rw [map_zero, map_zero, LinearMap.lTensor_tmul, TensorProduct.rid_tmul] at h3
    exact (smul_eq_zero.1 h3).resolve_left hφ
  have h1 : Comod.Hom.toLinearMap j 1 = 0 := by
    rw [← one_smul (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) (Comod.Hom.toLinearMap j 1), ← hT,
      mul_smul, h0]
  exact one_ne_zero
    ((hpj 1).symm.trans ((congrArg (Comod.Hom.toLinearMap p) h1).trans (map_zero _)))

/-- A map of representations need not be a map of equivariant modules. -/
theorem not_full_forget :
    ¬ (EquivariantModule.forget (RightComodule.trivialAlgebra ℚ ℚ (ℚ × ℚ))).Full := by
  intro h
  obtain ⟨M, e, he⟩ := (isAlgebraCoaction_iff _).1
    (RightComodule.isAlgebraCoaction_trivialAlgebra (k := ℚ) (H := ℚ) (A := ℚ × ℚ))
  have hM (m : M.comod) : M.comod.coact m = m ⊗ₜ 1 := by
    rw [← e.apply_symm_apply m, he, RightComodule.trivialAlgebra_coact, LinearMap.rTensor_tmul]
    rfl
  let f : M.comod →ₗ[ℚ] M.comod := (e.toLinearMap.restrictScalars ℚ) ∘ₗ
    (LinearMap.prod (LinearMap.snd ℚ ℚ ℚ) (LinearMap.fst ℚ ℚ ℚ)) ∘ₗ
      e.symm.toLinearMap.restrictScalars ℚ
  let F : M.comod ⟶ M.comod := Comod.ofHom f (LinearMap.ext fun m => by simp [hM])
  obtain ⟨g, hg⟩ := h.map_surjective (X := M) (Y := M) F
  have hg' (x : ℚ × ℚ) : g.toLinearMap (e x) = e (x.2, x.1) :=
    (LinearMap.congr_fun (congrArg Comod.Hom.toLinearMap hg) (e x)).trans
      (show f (e x) = e (x.2, x.1) by simp [f])
  have h1 := map_smul g.toLinearMap ((1, 0) : ℚ × ℚ) (e (1, 0))
  rw [← map_smul e, hg', hg', ← map_smul e] at h1
  simpa using congrArg Prod.snd (e.injective h1)

end Published3.EquivariantModuleSanity
