import Canon.Other.Proofs.Algebra.MoritaBicategory.StellarHom
import Canon.Other.Proofs.Lemmas.Algebra.MoritaBicategory.GeneratedMaps
import Canon.Other.Proofs.Lemmas.TQFT.Extended.StellarModel.Circle
import Canon.Other.Proofs.Lemmas.TQFT.Extended.StellarModel.Symmetry

/-!
# The squares of a morphism of stellar algebras at the elbows

A morphism of stellar algebras is a Morita context `f` with an isomorphism of the transferred
context with that of the target. So an element of the target's context is made of triples
`y ⊗ m ⊗ x` and the two pairings with `f` identify the bimodules of the elbows with those of the
source conjugated by the bimodule of `f` in both factors. On triples the identifications send names to
names.
-/

universe u

namespace Canon.StellarHom

open CategoryTheory Bicategory MulOpposite Alg2
open Canon.SymmetricMonoidalBicategoryData
open scoped TensorProduct

variable {k : Type u} [CommRing k] {A B : Alg2 k} {S : StellarStructure A} {T : StellarStructure B}
  (f : StellarHom S T)

/-- The bimodule of the morphism, in two factors. -/
noncomputable abbrev pairHom : tensorObj A A ⟶ tensorObj B B :=
  tensorHom f.context.hom f.context.hom

/-- The two pairings with the morphism, applied to two pure tensors. -/
noncomputable def pairedScalar :
    space f.context.inv →ₗ[k] space f.context.inv →ₗ[k]
      space f.context.hom ⊗[k] space f.context.hom →ₗ[k] A ⊗[k] A :=
  LinearMap.mk₂ k
    (fun y x => TensorProduct.map (unitPairing f.context x) (unitPairing f.context y))
    (fun y y' x => by rw [map_add, TensorProduct.map_add_right])
    (fun c y x => by rw [map_smul, TensorProduct.map_smul_right])
    (fun y x x' => by rw [map_add, TensorProduct.map_add_left])
    (fun c y x => by rw [map_smul, TensorProduct.map_smul_left])

/-- A triple evaluated on two elements of the morphism. -/
noncomputable def evForm :
    space f.context.inv →ₗ[k] space S.context.hom →ₗ[k] space f.context.inv →ₗ[k]
      (space f.context.hom ⊗[k] space f.context.hom →ₗ[k] space S.context.hom) :=
  LinearMap.mk₂ k
    (fun y m => ((LinearMap.llcomp k (space f.context.hom ⊗[k] space f.context.hom) (A ⊗[k] A)
      (space S.context.hom)) ((evAct S.context).flip m)).comp (f.pairedScalar y))
    (fun y y' m => by ext; simp)
    (fun c y m => by ext; simp)
    (fun y m m' => by ext; simp)
    (fun c y m => by ext; simp)

lemma evForm_tmul (y : space f.context.inv) (m : space S.context.hom) (x : space f.context.inv)
    (p q : space f.context.hom) :
    f.evForm y m x (p ⊗ₜ q) =
      evAct S.context (unitPairing f.context x p ⊗ₜ unitPairing f.context y q) m :=
  rfl

/-- The evaluation of a transferred element on two elements of the morphism. -/
noncomputable def evPair :
    space T.context.hom →ₗ[k]
      (space f.context.hom ⊗[k] space f.context.hom →ₗ[k] space S.context.hom) :=
  (transferLift f.context f.evForm
    (fun y m a x => TensorProduct.ext' fun p q => by
      rw [evForm_tmul, evForm_tmul, evAct_tmul, evAct_tmul, unitPairing_lact, ract_mul])
    (fun y a m x => TensorProduct.ext' fun p q => by
      rw [evForm_tmul, evForm_tmul, evAct_tmul, evAct_tmul, unitPairing_lact, opLin_mul,
        LinearEquiv.apply_symm_apply, lact_mul, ract_lact])).comp
    (app f.iso.homIso.inv)

lemma evPair_mk (y : space f.context.inv) (m : space S.context.hom) (x : space f.context.inv)
    (p q : space f.context.hom) :
    f.evPair (app f.iso.homIso.hom (transferMk f.context S.context y m x)) (p ⊗ₜ q) =
      evAct S.context (unitPairing f.context x p ⊗ₜ unitPairing f.context y q) m := by
  refine (congrArg (fun φ : space f.context.hom ⊗[k] space f.context.hom →ₗ[k]
    space S.context.hom => φ (p ⊗ₜ q)) ((congrArg (transferLift f.context f.evForm _ _)
      (app_inv_app_hom f.iso.homIso _)).trans
      (transferLift_transferMk f.context f.evForm _ _ y m x))).trans ?_
  rfl

lemma evPair_ract (n : space T.context.hom) (b : B ⊗[k] B)
    (w : space f.context.hom ⊗[k] space f.context.hom) :
    f.evPair (evAct T.context b n) w = f.evPair n (lact f.pairHom b w) := by
  induction b using TensorProduct.induction_on with
  | zero =>
    rw [map_zero, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]
    exact (((congrArg (f.evPair n) (LinearMap.map_zero₂ (lact f.pairHom) w)).trans
      (map_zero _))).symm
  | add b b' hb hb' =>
    rw [map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, hb, hb']
    exact (((congrArg (f.evPair n) (LinearMap.map_add₂ (lact f.pairHom) b b' w)).trans
      (map_add _ _ _))).symm
  | tmul b b' =>
    induction w using TensorProduct.induction_on with
    | zero =>
      exact (map_zero _).trans ((((congrArg (f.evPair n) (map_zero (lact f.pairHom _))).trans
        (map_zero _))).symm)
    | add w w' hw hw' =>
      exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hw hw').trans
        (((congrArg (f.evPair n) (map_add (lact f.pairHom _) w w')).trans
          (map_add _ _ _))).symm)
    | tmul p q =>
      refine Eq.trans ?_ (congrArg (f.evPair n)
        (lact_tmk f.context.hom f.context.hom b b' p q)).symm
      obtain ⟨z, rfl⟩ : ∃ z, app f.iso.homIso.hom z = n :=
        ⟨_, app_hom_app_inv f.iso.homIso n⟩
      induction z using transferMk_induction with
      | zero => simp only [map_zero]; rfl
      | add z z' hz hz' =>
        simp only [map_add, LinearMap.add_apply, hz, hz']
        exact (LinearMap.add_apply _ _ _).symm
      | mk y m x =>
        rw [evAct_tmul, ← app_ract, ← app_lact, ract_transferMk, lact_transferMk,
          LinearEquiv.symm_apply_apply]
        refine (f.evPair_mk _ _ _ p q).trans (Eq.trans ?_ (f.evPair_mk y m x _ _).symm)
        rw [unitPairing_balance, unitPairing_balance]

/-- From the target's elbow on two copies of the morphism to the source's elbow. -/
noncomputable def evMap : space (f.pairHom ≫ evMor T.context) →ₗ[k] space (evMor S.context) :=
  (evElt S.context).toLinearMap.comp
    (cdesc (f := f.pairHom) (g := evMor T.context)
      (show space (evMor T.context) →ₗ[k] space f.pairHom →ₗ[k] space S.context.hom from f.evPair)
      f.evPair_ract)

lemma evMap_cmk (n : space T.context.hom) (p q : space f.context.hom) :
    f.evMap (cmk f.pairHom (evMor T.context) (evElt T.context n)
      (tmk f.context.hom f.context.hom p q)) = evElt S.context (f.evPair n (p ⊗ₜ q)) :=
  congrArg (evElt S.context) (cdesc_cmk f.pairHom (evMor T.context) _ _ _ _)

/-- The elbow of the target on a triple. -/
noncomputable def evName (y : space f.context.inv) (m : space S.context.hom)
    (x : space f.context.inv) : space (evMor T.context) :=
  evElt T.context (app f.iso.homIso.hom (transferMk f.context S.context y m x))

/-- Two elements of the morphism beside each other. -/
noncomputable def pairElt :
    space f.context.hom →ₗ[k] space f.context.hom →ₗ[k] space f.pairHom :=
  tmk f.context.hom f.context.hom

/-- The elbow of the target on a triple, linearly. -/
noncomputable def evNameMap :
    space f.context.inv →ₗ[k] space S.context.hom →ₗ[k] space f.context.inv →ₗ[k]
      space (evMor T.context) :=
  (transferMkMap f.context S.context).compr₂
    (LinearMap.llcomp k (space f.context.inv) (space (transferContext f.context S.context).hom)
      (space (evMor T.context))
      ((evElt T.context).toLinearMap.comp (app f.iso.homIso.hom)))

lemma lact_ract_evName (y x : space f.context.inv) (m : space S.context.hom) (b b' : B) :
    ract (evMor T.context) (f.evName y m x) (b ⊗ₜ b') =
      f.evName (ract f.context.inv y b') m (ract f.context.inv x b) := by
  refine (ract_evElt T.context _ b b').trans (congrArg (evElt T.context) ?_)
  rw [← app_ract, ← app_lact, ract_transferMk, lact_transferMk, LinearEquiv.symm_apply_apply]

/-- A triple with two elements of the morphism, as a map of the middle element. -/
noncomputable def evTriple :
    space S.context.hom →ₗ[k] space f.context.inv →ₗ[k] space f.context.hom →ₗ[k]
      space f.context.inv →ₗ[k] space f.context.hom →ₗ[k]
        space (f.pairHom ≫ evMor T.context) :=
  LinearMap.mk₂ k
    (fun m x => LinearMap.mk₂ k
      (fun p y => (cmk f.pairHom (evMor T.context) (f.evNameMap y m x)).comp (f.pairElt p))
      (fun p p' y => by ext; simp) (fun c p y => by ext; simp)
      (fun p y y' => by ext; simp) (fun c p y => by ext; simp))
    (fun m m' x => by ext; simp)
    (fun c m x => by ext; simp)
    (fun m x x' => by ext; simp)
    (fun c m x => by ext; simp)

lemma evTriple_apply (m : space S.context.hom) (x y : space f.context.inv)
    (p q : space f.context.hom) :
    f.evTriple m x p y q = cmk f.pairHom (evMor T.context) (f.evName y m x)
      (tmk f.context.hom f.context.hom p q) := rfl

lemma evTriple_balance_left (m : space S.context.hom) (x y : space f.context.inv) (b : B)
    (p : space f.context.hom) :
    f.evTriple m (ract f.context.inv x b) p y = f.evTriple m x (lact f.context.hom b p) y := by
  refine LinearMap.ext fun q => ?_
  rw [evTriple_apply, evTriple_apply]
  have h := cmk_ract f.pairHom (evMor T.context) (f.evName y m x) (b ⊗ₜ[k] (1 : B))
    (tmk f.context.hom f.context.hom p q)
  rw [lact_ract_evName, ract_one] at h
  refine h.trans (congrArg (cmk f.pairHom (evMor T.context) _) ?_)
  exact (lact_tmk _ _ _ _ _ _).trans
    (congrArg (tmk f.context.hom f.context.hom _) (lact_one _ _))

lemma evTriple_balance_right (m : space S.context.hom) (x y : space f.context.inv) (b : B)
    (p q : space f.context.hom) :
    f.evTriple m x p (ract f.context.inv y b) q =
      f.evTriple m x p y (lact f.context.hom b q) := by
  rw [evTriple_apply, evTriple_apply]
  have h := cmk_ract f.pairHom (evMor T.context) (f.evName y m x) ((1 : B) ⊗ₜ[k] b)
    (tmk f.context.hom f.context.hom p q)
  rw [lact_ract_evName, ract_one] at h
  refine h.trans (congrArg (cmk f.pairHom (evMor T.context) _) ?_)
  exact (lact_tmk _ _ _ _ _ _).trans
    (congrArg (fun z => tmk f.context.hom f.context.hom z _) (lact_one _ _))

/-- An element beside two elements representing elements of the source. -/
noncomputable def evInsert :
    space S.context.hom →ₗ[k] space (f.context.hom ≫ f.context.inv) →ₗ[k]
      space (f.context.hom ≫ f.context.inv) →ₗ[k] space (f.pairHom ≫ evMor T.context) where
  toFun m := cdesc (f := f.context.hom) (g := f.context.inv)
    (LinearMap.mk₂ k
      (fun x p => cdesc (f := f.context.hom) (g := f.context.inv) (f.evTriple m x p)
        fun y b q => f.evTriple_balance_right m x y b p q)
      (fun x x' p => cmk_ext _ _ fun y q => by simp) (fun c x p => cmk_ext _ _ fun y q => by simp)
      (fun x p p' => cmk_ext _ _ fun y q => by simp) (fun c x p => cmk_ext _ _ fun y q => by simp))
    fun x b p => cmk_ext _ _ fun y q => by simp [evTriple_balance_left]
  map_add' m m' := cmk_ext _ _ fun x p => cmk_ext _ _ fun y q => by simp
  map_smul' c m := cmk_ext _ _ fun x p => cmk_ext _ _ fun y q => by simp

lemma evInsert_cmk (m : space S.context.hom) (x y : space f.context.inv)
    (p q : space f.context.hom) :
    f.evInsert m (cmk f.context.hom f.context.inv x p) (cmk f.context.hom f.context.inv y q) =
      cmk f.pairHom (evMor T.context) (f.evName y m x)
        (tmk f.context.hom f.context.hom p q) := by
  simp [evInsert, evTriple_apply]

/-- Acting on the middle element is acting on the two represented elements. -/
lemma evInsert_evAct (a a' : A) (m : space S.context.hom)
    (E E' : space (f.context.hom ≫ f.context.inv)) :
    f.evInsert (evAct S.context (a ⊗ₜ a') m) E E' =
      f.evInsert m (lact _ a E) (lact _ a' E') := by
  induction E using cmk_induction with
  | zero => simp
  | add E₁ E₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | tmul x p =>
    induction E' using cmk_induction with
    | zero => simp
    | add E₁ E₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul y q =>
      rw [lact_cmk, lact_cmk, evInsert_cmk, evInsert_cmk, evName, evName, evAct_tmul,
        transferMk_balance_left, LinearEquiv.symm_apply_apply, transferMk_balance_right]

/-- The represented element, at the two pairings. -/
lemma evMap_evInsert (m : space S.context.hom) (E E' : space (f.context.hom ≫ f.context.inv)) :
    f.evMap (f.evInsert m E E') = evElt S.context
      (evAct S.context (app f.context.unit.inv E ⊗ₜ app f.context.unit.inv E') m) := by
  induction E using cmk_induction with
  | zero =>
    simp only [map_zero, LinearMap.zero_apply]
    erw [TensorProduct.zero_tmul, map_zero]
  | add E₁ E₂ h₁ h₂ =>
    have h : ∀ a a' b : A, evElt S.context (evAct S.context ((a + a') ⊗ₜ b) m) =
        evElt S.context (evAct S.context (a ⊗ₜ b) m) +
          evElt S.context (evAct S.context (a' ⊗ₜ b) m) := fun a a' b => by
      simp only [TensorProduct.add_tmul, map_add, LinearMap.add_apply]
    simp only [map_add, LinearMap.add_apply, h₁, h₂]
    exact (h _ _ _).symm
  | tmul x p =>
    induction E' using cmk_induction with
    | zero =>
      simp only [map_zero]
      erw [TensorProduct.tmul_zero, map_zero]
    | add E₁ E₂ h₁ h₂ =>
      have h : ∀ a b b' : A, evElt S.context (evAct S.context (a ⊗ₜ (b + b')) m) =
          evElt S.context (evAct S.context (a ⊗ₜ b) m) +
            evElt S.context (evAct S.context (a ⊗ₜ b') m) := fun a b b' => by
        simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply]
      simp only [map_add, h₁, h₂]
      exact (h _ _ _).symm
    | tmul y q =>
      rw [evInsert_cmk, evName, evMap_cmk, evPair_mk]
      rfl

/-- The representative of the unit of the source. -/
noncomputable def unitRepr : space (f.context.hom ≫ f.context.inv) :=
  app f.context.unit.hom (1 : A)

lemma lact_unitRepr (a : A) :
    lact (f.context.hom ≫ f.context.inv) a f.unitRepr = app f.context.unit.hom a :=
  (app_lact f.context.unit.hom a (1 : A)).symm.trans
    (congrArg (app f.context.unit.hom) (mul_one a))

lemma app_unit_inv_unitRepr : app f.context.unit.inv f.unitRepr = (1 : A) :=
  app_inv_app_hom f.context.unit _

lemma evMap_evInsert_unitRepr (m : space S.context.hom) :
    f.evMap (f.evInsert m f.unitRepr f.unitRepr) = evElt S.context m := by
  rw [evMap_evInsert]
  refine congrArg (evElt S.context) ?_
  refine (congrArg (fun a : A => evAct S.context (a ⊗ₜ a) m) f.app_unit_inv_unitRepr).trans ?_
  exact S.evAct_one m

lemma evInsert_evPair (n : space T.context.hom) (p q : space f.context.hom) :
    f.evInsert (f.evPair n (p ⊗ₜ q)) f.unitRepr f.unitRepr =
      cmk f.pairHom (evMor T.context) (evElt T.context n)
        (tmk f.context.hom f.context.hom p q) := by
  obtain ⟨z, rfl⟩ : ∃ z, app f.iso.homIso.hom z = n := ⟨_, app_hom_app_inv f.iso.homIso n⟩
  induction z using transferMk_induction with
  | zero => simp only [map_zero, LinearMap.zero_apply]; rfl
  | add z z' hz hz' =>
    simp only [map_add, LinearMap.add_apply, hz, hz']
    exact (LinearMap.add_apply _ _ _).symm
  | mk y m x =>
    rw [evPair_mk, evInsert_evAct, lact_unitRepr, lact_unitRepr]
    refine Eq.trans ?_ (f.evInsert_cmk m x y p q)
    exact congrArg₂ (fun E E' => f.evInsert m E E') (app_hom_app_inv f.context.unit _)
      (app_hom_app_inv f.context.unit _)

/-- From the source's elbow to the target's on two copies of the morphism. -/
noncomputable def evMapInv :
    space (evMor S.context) →ₗ[k] space (f.pairHom ≫ evMor T.context) :=
  ((f.evInsert.flip f.unitRepr).flip f.unitRepr).comp (evElt S.context).symm.toLinearMap

lemma evMapInv_apply (m : space S.context.hom) :
    f.evMapInv (evElt S.context m) = f.evInsert m f.unitRepr f.unitRepr :=
  congrArg (fun m => f.evInsert m f.unitRepr f.unitRepr) ((evElt S.context).symm_apply_apply m)

lemma evMapInv_comp_evMap : f.evMapInv.comp f.evMap = LinearMap.id := by
  refine cmk_ext _ _ fun n w => ?_
  obtain ⟨n, rfl⟩ := (evElt T.context).surjective n
  induction w using tmk_induction with
  | zero =>
    exact (congrArg (f.evMapInv.comp f.evMap) (map_zero _)).trans
      ((map_zero _).trans (congrArg LinearMap.id (map_zero (cmk f.pairHom _ _)).symm))
  | add w w' hw hw' =>
    exact (congrArg (f.evMapInv.comp f.evMap) (map_add _ w w')).trans ((map_add _ _ _).trans
      ((congrArg₂ (· + ·) hw hw').trans
        ((map_add LinearMap.id _ _).symm.trans (congrArg LinearMap.id (map_add _ w w').symm))))
  | tmul p q =>
    exact (congrArg f.evMapInv (f.evMap_cmk n p q)).trans
      ((f.evMapInv_apply _).trans (f.evInsert_evPair n p q))

lemma evPair_tmul_ract (n : space T.context.hom) (p q : space f.context.hom) (a a' : A) :
    f.evPair n (ract f.context.hom p a ⊗ₜ ract f.context.hom q a') =
      evAct S.context (a ⊗ₜ a') (f.evPair n (p ⊗ₜ q)) := by
  obtain ⟨z, rfl⟩ : ∃ z, app f.iso.homIso.hom z = n := ⟨_, app_hom_app_inv f.iso.homIso n⟩
  induction z using transferMk_induction with
  | zero => simp
  | add z z' hz hz' => simp only [map_add, LinearMap.add_apply, hz, hz']
  | mk y m x =>
    rw [evPair_mk, evPair_mk, ← S.evAct_mul, Algebra.TensorProduct.tmul_mul_tmul,
      unitPairing_ract, unitPairing_ract]

lemma evMap_ract (n : space T.context.hom) (w : space f.pairHom) (r : A ⊗[k] A) :
    f.evMap (cmk f.pairHom (evMor T.context) (evElt T.context n) (ract f.pairHom w r)) =
      ract (evMor S.context) (f.evMap (cmk f.pairHom (evMor T.context) (evElt T.context n) w)) r :=
  LinearMap.congr_fun₂
    (f := (ract f.pairHom).compr₂
      (f.evMap.comp (cmk f.pairHom (evMor T.context) (evElt T.context n))))
    (g := (ract (evMor S.context)).comp
      (f.evMap.comp (cmk f.pairHom (evMor T.context) (evElt T.context n))))
    (tensor_ext₄ (P := space f.context.hom) (Q := space f.context.hom) (R := A) (S := A)
      fun p q a a' => (f.evMap_cmk n _ _).trans
        ((congrArg (evElt S.context) (f.evPair_tmul_ract n p q a a')).trans
          (congrArg (fun m => ract (evMor S.context) m (a ⊗ₜ a')) (f.evMap_cmk n p q)).symm)) w r

/-- The target's elbow on two copies of the morphism is the source's elbow. -/
noncomputable def evIso : f.pairHom ≫ evMor T.context ≅ evMor S.context :=
  isoMk
    (LinearEquiv.ofLinearMap f.evMap f.evMapInv
      (LinearMap.ext fun m => by
        obtain ⟨m, rfl⟩ := (evElt S.context).surjective m
        exact (congrArg f.evMap (f.evMapInv_apply m)).trans (f.evMap_evInsert_unitRepr m))
      f.evMapInv_comp_evMap)
    (fun c z => by
      rw [lact_unitAlg, lact_unitAlg]
      exact map_smul f.evMap c z)
    (comm_ract_of_cmk f.pairHom (evMor T.context) (N := evMor S.context) f.evMap fun n w r => by
      obtain ⟨n, rfl⟩ := (evElt T.context).surjective n
      exact f.evMap_ract n w r)

lemma app_evIso (y : space f.context.inv) (m : space S.context.hom) (x : space f.context.inv)
    (p q : space f.context.hom) :
    app f.evIso.hom (cmk f.pairHom (evMor T.context) (f.evName y m x) (f.pairElt p q)) =
      evElt S.context
        (evAct S.context (unitPairing f.context x p ⊗ₜ unitPairing f.context y q) m) :=
  (f.evMap_cmk _ p q).trans (congrArg (evElt S.context) (f.evPair_mk y m x p q))

lemma pairElt_ract (p q : space f.context.hom) (a a' : A) :
    f.pairElt (ract f.context.hom p a) (ract f.context.hom q a') =
      ract f.pairHom (f.pairElt p q) (a ⊗ₜ a') :=
  (ract_tmk _ _ _ _ _ _).symm

lemma pairElt_lact (p q : space f.context.hom) (b b' : B) :
    f.pairElt (lact f.context.hom b p) (lact f.context.hom b' q) =
      lact f.pairHom (b ⊗ₜ b') (f.pairElt p q) :=
  (lact_tmk _ _ _ _ _ _).symm

/-- A triple of the turned elbow as the source's turned elbow beside two elements. -/
noncomputable def coevForm :
    space f.context.hom →ₗ[k] space S.context.inv →ₗ[k] space f.context.hom →ₗ[k]
      space (coevMor S.context ≫ f.pairHom) :=
  LinearMap.mk₂ k
    (fun p n => ((cmk (coevMor S.context) f.pairHom).flip (coevElt S.context n)).comp (f.pairElt p))
    (fun p p' n => by ext; simp) (fun c p n => by ext; simp)
    (fun p n n' => by ext; simp) (fun c p n => by ext; simp)

lemma coevForm_apply (p : space f.context.hom) (n : space S.context.inv)
    (q : space f.context.hom) :
    f.coevForm p n q = cmk (coevMor S.context) f.pairHom (f.pairElt p q) (coevElt S.context n) :=
  rfl

/-- From the target's turned elbow to the source's with two copies of the morphism. -/
noncomputable def coevMap :
    space (coevMor T.context) →ₗ[k] space (coevMor S.context ≫ f.pairHom) :=
  ((transferLiftInv f.context f.coevForm
    (fun p a n q => by
      rw [coevForm_apply, coevForm_apply]
      conv_lhs => rw [← ract_one f.context.hom q, pairElt_ract]
      refine (cmk_ract _ _ _ _ _).trans (congrArg (cmk (coevMor S.context) f.pairHom _) ?_)
      rw [lact_coevElt]
      exact congrArg (fun m => coevElt S.context (lact S.context.inv a m))
        (ract_one S.context.inv n))
    (fun p n a q => by
      obtain ⟨a, rfl⟩ := (opLin A).surjective a
      rw [coevForm_apply, coevForm_apply, LinearEquiv.symm_apply_apply]
      conv_rhs => rw [← ract_one f.context.hom p, pairElt_ract]
      refine Eq.trans ?_ (cmk_ract _ _ _ _ _).symm
      rw [lact_coevElt, lact_one])).comp
    (app f.iso.invIso.inv)).comp (coevElt T.context).symm.toLinearMap

/-- The turned elbow of the target on a triple. -/
noncomputable def coevName (p : space f.context.hom) (n : space S.context.inv)
    (q : space f.context.hom) : space (coevMor T.context) :=
  coevElt T.context (app f.iso.invIso.hom (transferMkInv f.context S.context p n q))

lemma coevMap_coevName (p q : space f.context.hom) (n : space S.context.inv) :
    f.coevMap (f.coevName p n q) =
      cmk (coevMor S.context) f.pairHom (f.pairElt p q) (coevElt S.context n) :=
  (congrArg (transferLiftInv f.context f.coevForm _ _)
    ((congrArg (app f.iso.invIso.inv) ((coevElt T.context).symm_apply_apply _)).trans
      (app_inv_app_hom f.iso.invIso _))).trans
    (transferLiftInv_transferMkInv f.context f.coevForm _ _ p n q)

/-- Two elements of the morphism about an element of the source's turned elbow. -/
noncomputable def coevBack :
    space f.pairHom →ₗ[k] space S.context.inv →ₗ[k] space (coevMor T.context) :=
  TensorProduct.lift (LinearMap.mk₂ k
    (fun p q => (coevElt T.context).toLinearMap.comp
      ((app f.iso.invIso.hom).comp ((transferMkInvMap f.context S.context p).flip q)))
    (fun p p' q => by ext; simp)
    (fun c p q => by ext; simp)
    (fun p q q' => by ext; simp)
    (fun c p q => by ext; simp))

lemma coevBack_pairElt (p q : space f.context.hom) (n : space S.context.inv) :
    f.coevBack (f.pairElt p q) n = f.coevName p n q := rfl

lemma lact_coevName (b b' : B) (p : space f.context.hom) (n : space S.context.inv)
    (q : space f.context.hom) :
    lact (coevMor T.context) (b ⊗ₜ b') (f.coevName p n q) =
      f.coevName (lact f.context.hom b p) n (lact f.context.hom b' q) := by
  refine (lact_coevElt T.context b b' _).trans (congrArg (coevElt T.context) ?_)
  rw [← app_ract, ← app_lact, ract_transferMkInv, lact_transferMkInv, LinearEquiv.symm_apply_apply]

lemma coevBack_balanced (w : space f.pairHom) (r : A ⊗[k] A) (n : space S.context.inv) :
    f.coevBack (ract f.pairHom w r) n = f.coevBack w (coevAct S.context r n) :=
  LinearMap.congr_fun₂
    (f := (ract f.pairHom).compr₂ (f.coevBack.flip n))
    (g := f.coevBack.compl₂ ((coevAct S.context).flip n))
    (tensor_ext₄ (P := space f.context.hom) (Q := space f.context.hom) (R := A) (S := A)
      fun p q a a' => by
        show f.coevBack (ract f.pairHom (f.pairElt p q) (a ⊗ₜ a')) n =
          f.coevBack (f.pairElt p q) (coevAct S.context (a ⊗ₜ a') n)
        rw [← pairElt_ract, coevBack_pairElt, coevBack_pairElt, coevAct_tmul, coevName, coevName,
          transferMkInv_balance_left, transferMkInv_balance_right, LinearEquiv.symm_apply_apply])
    w r

/-- From the source's turned elbow with two copies of the morphism to the target's. -/
noncomputable def coevMapInv :
    space (coevMor S.context ≫ f.pairHom) →ₗ[k] space (coevMor T.context) :=
  cdesc (f := coevMor S.context) (g := f.pairHom)
    (f.coevBack.compl₂ (coevElt S.context).symm.toLinearMap)
    fun w r n => by
      obtain ⟨n, rfl⟩ := (coevElt S.context).surjective n
      exact f.coevBack_balanced w r n

lemma coevMapInv_cmk (p q : space f.context.hom) (n : space S.context.inv) :
    f.coevMapInv (cmk (coevMor S.context) f.pairHom (f.pairElt p q) (coevElt S.context n)) =
      f.coevName p n q :=
  (cdesc_cmk _ _ _ _ _ _).trans (f.coevBack_pairElt p q n)

lemma coevMapInv_comp_coevMap : f.coevMapInv.comp f.coevMap = LinearMap.id := by
  refine LinearMap.ext fun z => ?_
  obtain ⟨n, rfl⟩ := (coevElt T.context).surjective z
  obtain ⟨w, rfl⟩ : ∃ w, app f.iso.invIso.hom w = n := ⟨_, app_hom_app_inv f.iso.invIso n⟩
  induction w using transferMkInv_induction with
  | zero => simp
  | add w w' hw hw' => simp only [map_add] at hw hw' ⊢; rw [hw, hw']
  | mk p n q =>
    exact (congrArg f.coevMapInv (f.coevMap_coevName p q n)).trans (f.coevMapInv_cmk p q n)

lemma coevMap_comp_coevMapInv : f.coevMap.comp f.coevMapInv = LinearMap.id := by
  refine cmk_ext _ _ fun w n => ?_
  obtain ⟨n, rfl⟩ := (coevElt S.context).surjective n
  exact LinearMap.congr_fun (f := (f.coevMap.comp f.coevMapInv).comp
      ((cmk (coevMor S.context) f.pairHom).flip (coevElt S.context n)))
    (g := (cmk (coevMor S.context) f.pairHom).flip (coevElt S.context n))
    (tmk_ext fun p q => (congrArg f.coevMap (f.coevMapInv_cmk p q n)).trans
      (f.coevMap_coevName p q n)) w

lemma coevMapInv_lact (r : B ⊗[k] B) (w : space f.pairHom) (n : space S.context.inv) :
    f.coevMapInv (cmk (coevMor S.context) f.pairHom (lact f.pairHom r w)
        (coevElt S.context n)) =
      lact (coevMor T.context) r
        (f.coevMapInv (cmk (coevMor S.context) f.pairHom w (coevElt S.context n))) :=
  LinearMap.congr_fun₂
    (f := (lact f.pairHom).compr₂
      (f.coevMapInv.comp ((cmk (coevMor S.context) f.pairHom).flip (coevElt S.context n))))
    (g := (lact (coevMor T.context)).compl₂
      (f.coevMapInv.comp ((cmk (coevMor S.context) f.pairHom).flip (coevElt S.context n))))
    (tensor_ext₄ (P := B) (Q := B) (R := space f.context.hom) (S := space f.context.hom)
      fun b b' p q => (f.coevMapInv_cmk _ _ n).trans
        ((f.lact_coevName b b' p n q).symm.trans
          (congrArg (lact (coevMor T.context) (b ⊗ₜ b')) (f.coevMapInv_cmk p q n)).symm)) r w

/-- The target's turned elbow is the source's with two copies of the morphism. -/
noncomputable def coevIso : coevMor T.context ≅ coevMor S.context ≫ f.pairHom :=
  (isoMk (LinearEquiv.ofLinearMap f.coevMapInv f.coevMap f.coevMapInv_comp_coevMap
      f.coevMap_comp_coevMapInv)
    (comm_lact_of_cmk (coevMor S.context) f.pairHom (N := coevMor T.context) f.coevMapInv
      fun r w n => by
        obtain ⟨n, rfl⟩ := (coevElt S.context).surjective n
        exact f.coevMapInv_lact r w n)
    fun z c => by
      rw [ract_unitAlg, ract_unitAlg]
      exact map_smul f.coevMapInv c z).symm

/-- The names of the elements of the target's elbow are triples. -/
@[reducible]
noncomputable def genEv : Gen (evMor T.context) where
  carrier := space f.context.inv × space S.context.hom × space f.context.inv
  gen t := f.evName t.1 t.2.1 t.2.2

/-- The names of the elements of the target's turned elbow are triples. -/
@[reducible]
noncomputable def genCoev : Gen (coevMor T.context) where
  carrier := space f.context.hom × space S.context.inv × space f.context.hom
  gen t := f.coevName t.1 t.2.1 t.2.2

lemma isGenerating_genEv : letI := f.genEv; IsGenerating (evMor T.context) := by
  let := f.genEv
  refine ⟨fun zero add h x => ?_⟩
  obtain ⟨n, rfl⟩ := (evElt T.context).surjective x
  obtain ⟨z, rfl⟩ : ∃ z, app f.iso.homIso.hom z = n := ⟨_, app_hom_app_inv f.iso.homIso n⟩
  induction z using transferMk_induction with
  | zero => simpa using zero
  | add z z' hz hz' => simpa using add _ _ hz hz'
  | mk y m x =>
    have h' := h 1 (y, m, x)
    rwa [lact_one] at h'

lemma isGenerating_genCoev : letI := f.genCoev; IsGenerating (coevMor T.context) := by
  let := f.genCoev
  refine ⟨fun zero add h x => ?_⟩
  obtain ⟨n, rfl⟩ := (coevElt T.context).surjective x
  obtain ⟨z, rfl⟩ : ∃ z, app f.iso.invIso.hom z = n := ⟨_, app_hom_app_inv f.iso.invIso n⟩
  induction z using transferMkInv_induction with
  | zero => simpa using zero
  | add z z' hz hz' => simpa using add _ _ hz hz'
  | mk p n q =>
    have h' := h 1 (p, n, q)
    rwa [lact_one] at h'

/-- The names of the elements of the bimodule of the morphism are its elements. -/
@[reducible]
noncomputable def genHom : Gen f.context.hom := genSpace _

lemma isGenerating_genHom : letI := f.genHom; IsGenerating f.context.hom := by
  let := f.genHom
  exact ⟨fun _ _ h x => lact_one f.context.hom x ▸ h 1 x⟩

/-- The identification of the elbows sends names to names. -/
@[reducible]
noncomputable def genMapEvIso :
    letI := f.genEv; letI := f.genHom; GenMap f.evIso.hom :=
  letI := f.genEv; letI := f.genHom
  { map := fun x => evAct S.context
      (unitPairing f.context x.1.2.2 x.2.1 ⊗ₜ unitPairing f.context x.1.1 x.2.2) x.1.2.1
    app_gen := fun x => f.app_evIso x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2 }

/-- The identification of the turned elbows exchanges names. -/
@[reducible]
noncomputable def genIsoCoevIso :
    letI := f.genCoev; letI := f.genHom; GenIso f.coevIso :=
  letI := f.genCoev; letI := f.genHom
  { map :=
      { toFun := fun t => ((t.1, t.2.2), t.2.1)
        invFun := fun t => (t.1.1, t.2, t.1.2) }
    app_gen := fun t => f.coevMap_coevName t.1 t.2.2 t.2.1 }

/-- The square of the morphism at the elbow with two points as source. -/
noncomputable abbrev evSquare :
    BicatSquare (evMor S.context) (evMor T.context) f.pairHom (𝟙 (unit : Alg2 k)) :=
  f.evIso ≪≫ (ρ_ (evMor S.context)).symm

/-- The square of the morphism at the elbow with two points as target. -/
noncomputable abbrev coevSquare :
    BicatSquare (coevMor S.context) (coevMor T.context) (𝟙 (unit : Alg2 k)) f.pairHom :=
  λ_ (coevMor T.context) ≪≫ f.coevIso

end Canon.StellarHom
