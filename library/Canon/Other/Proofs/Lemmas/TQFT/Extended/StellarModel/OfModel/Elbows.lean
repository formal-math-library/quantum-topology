import Canon.Other.Proofs.Lemmas.TQFT.Extended.StellarModel.Cusp
import Canon.Other.Proofs.TQFT.Extended.BraidedElbows

/-!
# Elbows in the Morita bicategory

An elbow with two copies of an algebra as source is a bimodule from the algebra to its opposite,
and one with two copies as target a bimodule back. An elbow composed with the
braiding has the elements of the elbow itself.
-/

universe u

namespace Canon.Alg2

open CategoryTheory Bicategory MulOpposite
open Canon.SymmetricMonoidalBicategoryData
open scoped TensorProduct

variable {k : Type u} [CommRing k] {A : Alg2 k}
  (M : tensorObj A A ⟶ (unit : Alg2 k)) (N : (unit : Alg2 k) ⟶ tensorObj A A)

/-- Two elements acting on an elbow one after the other. -/
lemma ract_ract_tmul (x : space M) (a b a' b' : A) :
    ract M (ract M x (a ⊗ₜ[k] b)) (a' ⊗ₜ[k] b') = ract M x ((a * a') ⊗ₜ[k] (b * b')) :=
  (ract_mul M x (a ⊗ₜ[k] b) (a' ⊗ₜ[k] b')).symm.trans
    (congrArg (fun w : A ⊗[k] A => ract M x w) (Algebra.TensorProduct.tmul_mul_tmul a a' b b'))

/-- Two elements acting on a turned elbow one after the other. -/
lemma lact_lact_tmul (x : space N) (a b a' b' : A) :
    lact N (a ⊗ₜ[k] b) (lact N (a' ⊗ₜ[k] b') x) = lact N ((a * a') ⊗ₜ[k] (b * b')) x :=
  (lact_mul N (a ⊗ₜ[k] b) (a' ⊗ₜ[k] b') x).symm.trans
    (congrArg (fun w : A ⊗[k] A => lact N w x) (Algebra.TensorProduct.tmul_mul_tmul a a' b b'))

/-- An elbow with two points as source as a bimodule from the algebra to its opposite: the first
factor acts on the right, the second on the left. -/
noncomputable def unbendEv : A ⟶ opp A :=
  ofActions k A (opp A) (space M)
    ((ract M).flip.comp (((TensorProduct.mk k A A) 1).comp (opLin A).symm.toLinearMap))
    ((ract M).compl₂ ((TensorProduct.mk k A A).flip 1))
    (fun x => ract_one M x)
    (fun b b' x => by
      show ract M x ((1 : A) ⊗ₜ[k] (opLin A).symm (b * b')) =
        ract M (ract M x ((1 : A) ⊗ₜ[k] (opLin A).symm b')) ((1 : A) ⊗ₜ[k] (opLin A).symm b)
      rw [ract_ract_tmul, mul_one, opLin_symm_mul])
    (fun x => ract_one M x)
    (fun x a a' => by
      show ract M x ((a * a') ⊗ₜ[k] (1 : A)) =
        ract M (ract M x (a ⊗ₜ[k] (1 : A))) (a' ⊗ₜ[k] (1 : A))
      rw [ract_ract_tmul, mul_one])
    (fun b x a => by
      show ract M (ract M x ((1 : A) ⊗ₜ[k] (opLin A).symm b)) (a ⊗ₜ[k] (1 : A)) =
        ract M (ract M x (a ⊗ₜ[k] (1 : A))) ((1 : A) ⊗ₜ[k] (opLin A).symm b)
      rw [ract_ract_tmul, ract_ract_tmul, one_mul, mul_one, mul_one, one_mul])

/-- An elbow with two points as target as a bimodule from the opposite algebra to the algebra: the
first factor acts on the left, the second on the right. -/
noncomputable def unbendCoev : opp A ⟶ A :=
  ofActions k (opp A) A (space N)
    ((lact N).comp ((TensorProduct.mk k A A).flip 1))
    (((lact N).comp (((TensorProduct.mk k A A) 1).comp (opLin A).symm.toLinearMap)).flip)
    (fun x => lact_one N x)
    (fun a a' x => by
      show lact N ((a * a') ⊗ₜ[k] (1 : A)) x =
        lact N (a ⊗ₜ[k] (1 : A)) (lact N (a' ⊗ₜ[k] (1 : A)) x)
      rw [lact_lact_tmul, mul_one])
    (fun x => lact_one N x)
    (fun x b b' => by
      show lact N ((1 : A) ⊗ₜ[k] (opLin A).symm (b * b')) x =
        lact N ((1 : A) ⊗ₜ[k] (opLin A).symm b') (lact N ((1 : A) ⊗ₜ[k] (opLin A).symm b) x)
      rw [lact_lact_tmul, mul_one, opLin_symm_mul])
    (fun a x b => by
      show lact N ((1 : A) ⊗ₜ[k] (opLin A).symm b) (lact N (a ⊗ₜ[k] (1 : A)) x) =
        lact N (a ⊗ₜ[k] (1 : A)) (lact N ((1 : A) ⊗ₜ[k] (opLin A).symm b) x)
      rw [lact_lact_tmul, lact_lact_tmul, one_mul, mul_one, mul_one, one_mul])

/-- An element of an elbow as an element of its bimodule between the algebra and its opposite. -/
noncomputable def unbendEvElt : space M ≃ₗ[k] space (unbendEv M) := LinearEquiv.refl k _

/-- An element of a turned elbow as an element of its bimodule between the algebra and its
opposite. -/
noncomputable def unbendCoevElt : space N ≃ₗ[k] space (unbendCoev N) := LinearEquiv.refl k _

lemma lact_unbendEvElt (a : A) (m : space M) :
    lact (unbendEv M) (opLin A a) (unbendEvElt M m) =
      unbendEvElt M (ract M m ((1 : A) ⊗ₜ[k] a)) := rfl

lemma ract_unbendEvElt (m : space M) (a : A) :
    ract (unbendEv M) (unbendEvElt M m) a = unbendEvElt M (ract M m (a ⊗ₜ[k] (1 : A))) := rfl

lemma lact_unbendCoevElt (a : A) (n : space N) :
    lact (unbendCoev N) a (unbendCoevElt N n) =
      unbendCoevElt N (lact N (a ⊗ₜ[k] (1 : A)) n) := rfl

lemma ract_unbendCoevElt (n : space N) (a : A) :
    ract (unbendCoev N) (unbendCoevElt N n) (opLin A a) =
      unbendCoevElt N (lact N ((1 : A) ⊗ₜ[k] a) n) := rfl

section Turn

/-- An element of an elbow composed with the braiding, as an element of the elbow. -/
noncomputable def turnEv : space (braiding A A ≫ M) ≃ₗ[k] space M :=
  LinearEquiv.ofLinearMap (descPre (h := (commEquiv A A).toAlgHom) LinearMap.id)
    ((cmk (braiding A A) M).flip (pt (braiding (B := Alg2 k) A A)))
    (LinearMap.ext fun x =>
      (descPre_cmk (h := (commEquiv A A).toAlgHom) LinearMap.id x _).trans (ract_one M x))
    (cmk_ext _ _ fun x y => by
      show cmk (braiding A A) M (descPre (h := (commEquiv A A).toAlgHom) LinearMap.id
        (cmk (ofAlgHom (commEquiv A A).toAlgHom) M x y)) (pt (braiding (B := Alg2 k) A A)) = _
      refine (congrArg (fun w => cmk (braiding A A) M w (pt (braiding (B := Alg2 k) A A)))
        (descPre_cmk (h := (commEquiv A A).toAlgHom) LinearMap.id x y)).trans ?_
      refine (cmk_ract _ _ _ _ _).trans ?_
      exact congrArg (cmk (braiding A A) M x) (mul_one (M := (tensorAlg A A : Type u)) y))

lemma turnEv_cmk (m : space M) :
    turnEv M (cmk (braiding A A) M m (pt (braiding (B := Alg2 k) A A))) = m :=
  (turnEv M).apply_symm_apply m

/-- The right action passes the braiding. -/
lemma turnEv_ract (z : space (braiding A A ≫ M)) (w : A ⊗[k] A) :
    turnEv M (ract (braiding A A ≫ M) z w) =
      ract M (turnEv M z) (Algebra.TensorProduct.comm k A A w) :=
  descPre_ract (h := (commEquiv A A).toAlgHom) LinearMap.id w
    ((ract M).flip (Algebra.TensorProduct.comm k A A w)) (fun _ => rfl) z

/-- An element of a turned elbow composed with the braiding, read in the elbow. -/
noncomputable def turnCoevMap : space (N ≫ braiding A A) →ₗ[k] space N :=
  descPost (h := (commEquiv A A).toAlgHom)
    ((lact N).comp (Algebra.TensorProduct.comm k A A).symm.toLinearMap)
    (fun c c' x => by
      show lact N ((Algebra.TensorProduct.comm k A A).symm (c * c')) x = _
      rw [map_mul]
      exact lact_mul N _ _ x)
    LinearMap.id
    (fun b x => congrArg (fun c => lact N c x)
      ((Algebra.TensorProduct.comm k A A).symm_apply_apply b).symm)

lemma turnCoevMap_cmk (y : A ⊗[k] A) (x : space N) :
    turnCoevMap N (cmk N (braiding A A) y x) =
      lact N ((Algebra.TensorProduct.comm k A A).symm y) x := by
  unfold turnCoevMap
  exact descPost_cmk _ _ _ _ _ _

/-- An element of a turned elbow composed with the braiding, as an element of the elbow. -/
noncomputable def turnCoev : space (N ≫ braiding A A) ≃ₗ[k] space N :=
  LinearEquiv.ofLinearMap (turnCoevMap N)
    (cmk N (braiding A A) (pt (braiding (B := Alg2 k) A A)))
    (LinearMap.ext fun x => (turnCoevMap_cmk N _ x).trans
      ((congrArg (fun c => lact N c x) (map_one (Algebra.TensorProduct.comm k A A).symm)).trans
        (lact_one N x)))
    (cmk_ext _ _ fun y x => by
      show cmk N (braiding A A) (pt (braiding (B := Alg2 k) A A))
        (turnCoevMap N (cmk N (braiding A A) y x)) = _
      refine (congrArg (cmk N (braiding A A) (pt (braiding (B := Alg2 k) A A)))
        (turnCoevMap_cmk N y x)).trans ?_
      refine (cmk_ract _ _ _ _ _).symm.trans (congrArg (fun z => cmk N (braiding A A) z x) ?_)
      exact (one_mul (M := (tensorAlg A A : Type u)) _).trans
        ((Algebra.TensorProduct.comm k A A).apply_symm_apply y))

lemma turnCoev_cmk (y : A ⊗[k] A) (x : space N) :
    turnCoev N (cmk N (braiding A A) y x) =
      lact N ((Algebra.TensorProduct.comm k A A).symm y) x :=
  turnCoevMap_cmk N y x

lemma turnCoev_cmk_pt (n : space N) :
    turnCoev N (cmk N (braiding A A) (pt (braiding (B := Alg2 k) A A)) n) = n :=
  (turnCoev N).apply_symm_apply n

/-- The left action passes the braiding. -/
lemma turnCoev_lact (w : A ⊗[k] A) (z : space (N ≫ braiding A A)) :
    turnCoev N (lact (N ≫ braiding A A) w z) =
      lact N (Algebra.TensorProduct.comm k A A w) (turnCoev N z) := by
  induction z using cmk_induction with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul y x =>
    refine (congrArg (turnCoev N) (lact_cmk N (braiding A A) w y x)).trans ?_
    refine (turnCoev_cmk N _ x).trans (Eq.trans ?_
      (congrArg (lact N _) (turnCoev_cmk N y x)).symm)
    refine Eq.trans ?_ (lact_mul N _ _ x)
    exact congrArg (fun c => lact N c x)
      ((map_mul (Algebra.TensorProduct.comm k A A).symm w (show A ⊗[k] A from y)).trans rfl)

end Turn

end Canon.Alg2
