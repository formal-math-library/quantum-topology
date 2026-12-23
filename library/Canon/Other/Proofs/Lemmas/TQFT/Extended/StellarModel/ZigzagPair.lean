import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Zigzag
import Canon.Other.Proofs.Lemmas.TQFT.Extended.StellarModel.Elbows

/-!
# Pairs of elements in a zigzag

An element of an elbow and one of a turned elbow name an element of their zigzag, balanced and
linear over the algebra.
-/

universe u

namespace Canon.Alg2

open CategoryTheory Bicategory MulOpposite
open Canon.SymmetricMonoidalBicategoryData
open scoped TensorProduct

variable {k : Type u} [CommRing k] {A B C : Alg2 k} {X : Type u} [AddCommGroup X] [Module k X]

/-- Descent to a composite whose first factor is the bimodule of an algebra map. -/
noncomputable def descPre {h : A →ₐ[k] B} {g : B ⟶ C} (ψ : space g →ₗ[k] X) :
    space (ofAlgHom h ≫ g) →ₗ[k] X :=
  cdesc (f := ofAlgHom h) (g := g) ((ract g).compr₂ ψ) fun x b y => by
    exact congrArg ψ (ract_mul g x b y).symm

/-- `descPre` on a pure tensor. -/
lemma descPre_cmk {h : A →ₐ[k] B} {g : B ⟶ C} (ψ : space g →ₗ[k] X) (x : space g) (y : B) :
    descPre (h := h) ψ (cmk (ofAlgHom h) g x y) = ψ (ract g x y) :=
  cdesc_cmk _ _ _ _ _ _

/-- `descPre` carries the left action to any map to which `ψ` carries it. -/
lemma descPre_lact {h : A →ₐ[k] B} {g : B ⟶ C} (ψ : space g →ₗ[k] X) (c : C) (L : X →ₗ[k] X)
    (hψ : ∀ x, ψ (lact g c x) = L (ψ x)) (z : space (ofAlgHom h ≫ g)) :
    descPre (h := h) ψ (lact (ofAlgHom h ≫ g) c z) = L (descPre (h := h) ψ z) := by
  induction z using cmk_induction with
  | zero => simp
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul x y =>
    rw [lact_cmk]
    refine (descPre_cmk ψ _ y).trans ?_
    refine Eq.trans ?_ (congrArg L (descPre_cmk ψ x y)).symm
    exact (congrArg ψ (ract_lact g c x y)).trans (hψ _)

/-- `descPre` carries the right action to any map to which `ψ` carries the image action. -/
lemma descPre_ract {h : A →ₐ[k] B} {g : B ⟶ C} (ψ : space g →ₗ[k] X) (a : A) (R : X →ₗ[k] X)
    (hψ : ∀ x, ψ (ract g x (h a)) = R (ψ x)) (z : space (ofAlgHom h ≫ g)) :
    descPre (h := h) ψ (ract (ofAlgHom h ≫ g) z a) = R (descPre (h := h) ψ z) := by
  induction z using cmk_induction with
  | zero => simp
  | add z z' hz hz' => simp only [map_add, LinearMap.add_apply, hz, hz']
  | tmul x y =>
    rw [ract_cmk]
    refine (descPre_cmk ψ x _).trans ?_
    refine Eq.trans ?_ (congrArg R (descPre_cmk ψ x y)).symm
    exact (congrArg ψ (ract_mul g x (show B from y) (h a))).trans (hψ _)

/-- Descent to a composite whose last factor is the bimodule of an algebra map. -/
noncomputable def descPost {f : A ⟶ B} {h : B →ₐ[k] C} (L : C →ₗ[k] X →ₗ[k] X)
    (hL : ∀ c c' x, L (c * c') x = L c (L c' x)) (ψ : space f →ₗ[k] X)
    (hψ : ∀ b x, ψ (lact f b x) = L (h b) (ψ x)) : space (f ≫ ofAlgHom h) →ₗ[k] X :=
  cdesc (f := f) (g := ofAlgHom h) (L.compl₂ ψ) fun y b x =>
    (hL y (h b) (ψ x)).trans (congrArg (L y) (hψ b x).symm)

/-- `descPost` on a pure tensor. -/
lemma descPost_cmk {f : A ⟶ B} {h : B →ₐ[k] C} (L : C →ₗ[k] X →ₗ[k] X)
    (hL : ∀ c c' x, L (c * c') x = L c (L c' x)) (ψ : space f →ₗ[k] X)
    (hψ : ∀ b x, ψ (lact f b x) = L (h b) (ψ x)) (y : C) (x : space f) :
    descPost L hL ψ hψ (cmk f (ofAlgHom h) y x) = L y (ψ x) :=
  cdesc_cmk _ _ _ _ _ _

end Canon.Alg2

namespace Canon.StellarStructure

open CategoryTheory Bicategory Alg2
open Canon.SymmetricMonoidalBicategoryData

variable {k : Type u} [CommRing k] {A : Alg2 k}

variable (A) in
/-- The inverse associator under a zigzag. -/
noncomputable abbrev cuspAssoc : tensorAlg A (tensorAlg A A) ⟶ tensorAlg (tensorAlg A A) A :=
  ofAlgHom (assocEquiv A A A).symm.toAlgHom

variable (A) in
/-- The left unitor at the end of a zigzag. -/
noncomputable abbrev cuspUnitor : tensorAlg (unitAlg k) A ⟶ A :=
  ofAlgHom (leftUnitEquiv A).toAlgHom

/-- Moving an image of an element of the source algebra across a composite with the bimodule of an
algebra map. -/
lemma cmk_ract_onePt {B C D : Alg2 k} (h : B →ₐ[k] C) (g : C ⟶ D) (x : space g) (z : B) :
    cmk (ofAlgHom h) g (ract g x (h z)) (onePt h) =
      ract (ofAlgHom h ≫ g) (cmk (ofAlgHom h) g x (onePt h)) z := by
  rw [ract_cmk, ract_onePt, cmk_ract]

end Canon.StellarStructure

namespace Canon.Alg2

open CategoryTheory Bicategory MulOpposite
open Canon.SymmetricMonoidalBicategoryData
open scoped TensorProduct

variable {k : Type u} [CommRing k] {A : Alg2 k}
  (M : tensorObj A A ⟶ (unit : Alg2 k)) (N : (unit : Alg2 k) ⟶ tensorObj A A)

/-- An element beside the evaluation and one of the coevaluation, in their zigzag. -/
noncomputable abbrev zigzagPair (x : space (tensorBimodule M (𝟙 A))) (n : space N) :
    space (zigzagFst M N) :=
  cmk (ofAlgHom (rightUnitEquiv A).toAlgHom)
    (tensorBimodule (𝟙 A) N ≫ StellarStructure.cuspAssoc A ≫ tensorBimodule M (𝟙 A) ≫
      StellarStructure.cuspUnitor A)
    (cmk (tensorBimodule (𝟙 A) N)
      (StellarStructure.cuspAssoc A ≫ tensorBimodule M (𝟙 A) ≫ StellarStructure.cuspUnitor A)
      (cmk (StellarStructure.cuspAssoc A) (tensorBimodule M (𝟙 A) ≫ StellarStructure.cuspUnitor A)
        (cmk (tensorBimodule M (𝟙 A)) (StellarStructure.cuspUnitor A)
          (onePt (leftUnitEquiv A).toAlgHom) x)
        (onePt (assocEquiv A A A).symm.toAlgHom))
      (tmk (𝟙 A) N (1 : A) n))
    (onePt (rightUnitEquiv A).toAlgHom)

set_option backward.isDefEq.respectTransparency false in
/-- The pair of two elements in a zigzag, as a bilinear map. -/
noncomputable def zigzagEltMap : space N →ₗ[k] space M →ₗ[k] space (zigzagFst M N) :=
  LinearMap.mk₂ k (fun n m => zigzagPair M N (tmk M (𝟙 A) m (1 : A)) n)
    (fun n n' m => by
      show cmk _ _ (cmk _ _ _ (tmk (𝟙 A) N _ (n + n'))) _ = _
      rw [map_add, map_add, map_add, LinearMap.add_apply])
    (fun c n m => by
      show cmk _ _ (cmk _ _ _ (tmk (𝟙 A) N _ (c • n))) _ = _
      rw [map_smul, map_smul, map_smul, LinearMap.smul_apply])
    (fun n m m' => by
      show cmk _ _ (cmk _ _ (cmk _ _ (cmk _ _ _ (tmk M (𝟙 A) (m + m') _)) _) _) _ = _
      rw [map_add, LinearMap.add_apply, map_add, map_add, LinearMap.add_apply, map_add,
        LinearMap.add_apply, map_add, LinearMap.add_apply])
    (fun c n m => by
      show cmk _ _ (cmk _ _ (cmk _ _ (cmk _ _ _ (tmk M (𝟙 A) (c • m) _)) _) _) _ = _
      rw [map_smul, LinearMap.smul_apply, map_smul, map_smul, LinearMap.smul_apply,
        map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply])

lemma zigzagEltMap_apply (n : space N) (m : space M) :
    zigzagEltMap M N n m = zigzagPair M N (tmk M (𝟙 A) m (1 : A)) n := rfl

variable {M N}

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
-- The zigzag composite has five bimodules to unfold.
/-- The three strands move across the middle associator. -/
lemma zigzagPair_ract (p q v : A) (x : space (tensorBimodule M (𝟙 A))) (n : space N) :
    zigzagPair M N
        (ract _ x ((assocEquiv A A A).symm.toAlgHom (p ⊗ₜ[k] (q ⊗ₜ[k] v)))) n =
      cmk (ofAlgHom (rightUnitEquiv A).toAlgHom)
        (tensorBimodule (𝟙 A) N ≫ StellarStructure.cuspAssoc A ≫ tensorBimodule M (𝟙 A) ≫
          StellarStructure.cuspUnitor A)
        (cmk (tensorBimodule (𝟙 A) N)
          (StellarStructure.cuspAssoc A ≫ tensorBimodule M (𝟙 A) ≫
            StellarStructure.cuspUnitor A)
          (cmk (StellarStructure.cuspAssoc A)
            (tensorBimodule M (𝟙 A) ≫ StellarStructure.cuspUnitor A)
            (cmk (tensorBimodule M (𝟙 A)) (StellarStructure.cuspUnitor A)
              (onePt (leftUnitEquiv A).toAlgHom) x)
            (onePt (assocEquiv A A A).symm.toAlgHom))
          (tmk (𝟙 A) N p (lact N (q ⊗ₜ[k] v) n)))
        (onePt (rightUnitEquiv A).toAlgHom) := by
  refine congrArg (fun w => cmk (ofAlgHom (rightUnitEquiv A).toAlgHom)
    (tensorBimodule (𝟙 A) N ≫ StellarStructure.cuspAssoc A ≫ tensorBimodule M (𝟙 A) ≫
      StellarStructure.cuspUnitor A) w (onePt (rightUnitEquiv A).toAlgHom)) ?_
  refine (congrArg (fun u => cmk (tensorBimodule (𝟙 A) N)
    (StellarStructure.cuspAssoc A ≫ tensorBimodule M (𝟙 A) ≫ StellarStructure.cuspUnitor A) u
    (tmk (𝟙 A) N (1 : A) n))
    ((congrArg (fun u => cmk (StellarStructure.cuspAssoc A)
        (tensorBimodule M (𝟙 A) ≫ StellarStructure.cuspUnitor A) u
        (onePt (assocEquiv A A A).symm.toAlgHom))
      (ract_cmk (tensorBimodule M (𝟙 A)) (StellarStructure.cuspUnitor A)
        (onePt (leftUnitEquiv A).toAlgHom) x
        ((assocEquiv A A A).symm.toAlgHom (p ⊗ₜ[k] (q ⊗ₜ[k] v)))).symm).trans
      (StellarStructure.cmk_ract_onePt (assocEquiv A A A).symm.toAlgHom
        (tensorBimodule M (𝟙 A) ≫ StellarStructure.cuspUnitor A) _ _))).trans ?_
  refine (cmk_ract _ _ _ _ _).trans (congrArg _ ?_)
  show lact (tensorBimodule (𝟙 A) N) (p ⊗ₜ[k] (q ⊗ₜ[k] v)) (tmk (𝟙 A) N (1 : A) n) = _
  rw [lact_tmk]
  exact congrArg (fun c => tmk (𝟙 A) N c _) ((lact_id p (1 : A)).trans (mul_one p))

set_option backward.isDefEq.respectTransparency false in
/-- The pair in a zigzag is balanced over the middle strand. -/
lemma zigzagEltMap_balance (a : A) (n : space N) (m : space M) :
    zigzagEltMap M N n (ract M m ((1 : A) ⊗ₜ[k] a)) =
      zigzagEltMap M N (lact N (a ⊗ₜ[k] (1 : A)) n) m := by
  rw [zigzagEltMap_apply, zigzagEltMap_apply]
  refine Eq.trans (congrArg (fun x => zigzagPair M N x n) ?_) (zigzagPair_ract 1 a 1 _ n)
  show _ = ract (tensorBimodule M (𝟙 A)) (tmk M (𝟙 A) m (1 : A))
    (((1 : A) ⊗ₜ[k] a) ⊗ₜ[k] (1 : A))
  rw [ract_tmk, ract_id, mul_one]

set_option backward.isDefEq.respectTransparency false in
/-- The left action on a pair in a zigzag. -/
lemma lact_zigzagEltMap (b : A) (n : space N) (m : space M) :
    lact (zigzagFst M N) b (zigzagEltMap M N n m) =
      zigzagEltMap M N (lact N ((1 : A) ⊗ₜ[k] b) n) m := by
  have h₁ : lact (StellarStructure.cuspUnitor A) b (onePt (leftUnitEquiv A).toAlgHom) =
      ract (StellarStructure.cuspUnitor A) (onePt (leftUnitEquiv A).toAlgHom)
        ((1 : k) ⊗ₜ[k] b) := by
    rw [ract_onePt]
    exact congrArg (fun c => lact (StellarStructure.cuspUnitor A) c
      (onePt (leftUnitEquiv A).toAlgHom)) (one_smul k b).symm
  have h₂ : lact (tensorBimodule M (𝟙 A)) ((1 : k) ⊗ₜ[k] b) (tmk M (𝟙 A) m (1 : A)) =
      ract (tensorBimodule M (𝟙 A)) (tmk M (𝟙 A) m (1 : A))
        ((assocEquiv A A A).symm.toAlgHom (1 ⊗ₜ[k] (1 ⊗ₜ[k] b))) := by
    show lact (tensorBimodule M (𝟙 A)) _ _ =
      ract (tensorBimodule M (𝟙 A)) _ (((1 : A) ⊗ₜ[k] (1 : A)) ⊗ₜ[k] b)
    rw [lact_tmk, ract_tmk, lact_id, ract_id, one_mul, mul_one]
    exact congrArg (fun x => tmk M (𝟙 A) x b) ((lact_one M m).trans (ract_one M m).symm)
  have h₃ : lact _ b (zigzagPair M N (tmk M (𝟙 A) m (1 : A)) n) =
      zigzagPair M N (lact (tensorBimodule M (𝟙 A)) ((1 : k) ⊗ₜ[k] b)
        (tmk M (𝟙 A) m (1 : A))) n := by
    refine (lact_cmk _ _ _ _ _).trans (congrArg (fun w => cmk _ _ w _) ?_)
    refine (lact_cmk _ _ _ _ _).trans (congrArg (fun w => cmk _ _ w _) ?_)
    refine (lact_cmk _ _ _ _ _).trans (congrArg (fun w => cmk _ _ w _) ?_)
    refine (lact_cmk _ _ _ _ _).trans ?_
    exact (congrArg (fun w => cmk (tensorBimodule M (𝟙 A)) (StellarStructure.cuspUnitor A) w _)
      h₁).trans (cmk_ract _ _ _ _ _)
  rw [zigzagEltMap_apply, zigzagEltMap_apply]
  exact h₃.trans ((congrArg (fun x => zigzagPair M N x n) h₂).trans (zigzagPair_ract 1 1 b _ n))

set_option backward.isDefEq.respectTransparency false in
/-- The right action on a pair in a zigzag. -/
lemma ract_zigzagEltMap (n : space N) (m : space M) (a : A) :
    ract (zigzagFst M N) (zigzagEltMap M N n m) a =
      zigzagEltMap M N n (ract M m (a ⊗ₜ[k] (1 : A))) := by
  rw [zigzagEltMap_apply, zigzagEltMap_apply]
  refine Eq.trans ?_ (Eq.trans (zigzagPair_ract a 1 1 (tmk M (𝟙 A) m (1 : A)) n).symm
    (congrArg (fun x => zigzagPair M N x n) ?_))
  · refine (ract_cmk _ _ _ _ _).trans ?_
    refine (congrArg (cmk _ _ _) (ract_onePt _ a)).trans ?_
    refine (cmk_ract _ _ _ _ _).symm.trans (congrArg (fun w => cmk _ _ w _) ?_)
    refine (ract_cmk _ _ _ _ _).trans (congrArg (cmk _ _ _) ?_)
    show ract (tensorBimodule (𝟙 A) N) (tmk (𝟙 A) N (1 : A) n) (a ⊗ₜ[k] (1 : k)) = _
    rw [ract_tmk, ract_id, one_mul]
    exact congrArg (tmk (𝟙 A) N a) ((ract_one N n).trans (lact_one N n).symm)
  · show ract (tensorBimodule M (𝟙 A)) (tmk M (𝟙 A) m (1 : A))
      ((a ⊗ₜ[k] (1 : A)) ⊗ₜ[k] (1 : A)) = _
    rw [ract_tmk, ract_id, one_mul]

end Canon.Alg2
