import Canon.Other.Proofs.Algebra.MoritaBicategory.Stellar
import Canon.Other.Proofs.Lemmas.Algebra.MoritaBicategory.Generated

/-!
# The elbows of an algebra with a Morita context to its opposite

For a Morita context `s` from `A` to its opposite, the bimodule of the context is a right module
over `A ⊗ A` and that of the inverse a left module: these are the values of the two elbows in an
unoriented field theory with value `A` at the point. The isomorphism of a stellar structure with the
conjugate exchanges the two factors.
-/

universe u

namespace Canon.Alg2

open CategoryTheory Bicategory MulOpposite
open Canon.SymmetricMonoidalBicategoryData
open scoped TensorProduct

variable {k : Type u} [CommRing k] {A : Alg2 k} (s : A ≌ opp A)

/-- The action of `A ⊗ A` on the bimodule of the context: the first factor on the right, the second
on the left through the opposite. -/
noncomputable def evAct : A ⊗[k] A →ₗ[k] space s.hom →ₗ[k] space s.hom :=
  TensorProduct.lift
    (((LinearMap.llcomp k (space s.hom) (space s.hom) (space s.hom)).flip.comp
      (ract s.hom).flip).compl₂ ((lact s.hom).comp (opLin A).toLinearMap))

lemma evAct_tmul (a b : A) (m : space s.hom) :
    evAct s (a ⊗ₜ b) m = lact s.hom (opLin A b) (ract s.hom m a) := rfl

/-- The action of `A ⊗ A` on the bimodule of the inverse: the first factor on the left, the second
on the right through the opposite. -/
noncomputable def coevAct : A ⊗[k] A →ₗ[k] space s.inv →ₗ[k] space s.inv :=
  TensorProduct.lift
    ((LinearMap.llcomp k (space s.inv) (space s.inv) (space s.inv)).compl₁₂ (lact s.inv)
      ((ract s.inv).flip.comp (opLin A).toLinearMap))

lemma coevAct_tmul (a b : A) (n : space s.inv) :
    coevAct s (a ⊗ₜ b) n = lact s.inv a (ract s.inv n (opLin A b)) := rfl

/-- The elbow with two points as source: the bimodule of the context as a right module over
`A ⊗ A`. -/
noncomputable def evMor : tensorObj A A ⟶ (unit : Alg2 k) :=
  ofActions k (tensorAlg A A) (unitAlg k) (space s.hom) (LinearMap.lsmul k (space s.hom))
    (evAct s).flip (fun x => one_smul k x) (fun c c' x => mul_smul c c' x)
    (fun x => by
      show evAct s ((1 : A) ⊗ₜ (1 : A)) x = x
      rw [evAct_tmul, ract_one]
      exact lact_one s.hom x)
    (fun x p q => by
      show evAct s (p * q) x = evAct s q (evAct s p x)
      induction p using TensorProduct.induction_on with
      | zero => simp
      | add p p' hp hp' => simp only [add_mul, map_add, LinearMap.add_apply, hp, hp']
      | tmul a b =>
        induction q using TensorProduct.induction_on with
        | zero => simp
        | add q q' hq hq' => simp only [mul_add, map_add, LinearMap.add_apply, hq, hq']
        | tmul a' b' =>
          rw [Algebra.TensorProduct.tmul_mul_tmul, evAct_tmul, evAct_tmul, evAct_tmul, opLin_mul,
            ract_mul, ract_lact, lact_mul])
    (fun c x p => map_smul (evAct s p) c x)

/-- The elbow with two points as target: the bimodule of the inverse as a left module over
`A ⊗ A`. -/
noncomputable def coevMor : (unit : Alg2 k) ⟶ tensorObj A A :=
  ofActions k (unitAlg k) (tensorAlg A A) (space s.inv) (coevAct s)
    (LinearMap.lsmul k (space s.inv)).flip
    (fun x => by
      show coevAct s ((1 : A) ⊗ₜ (1 : A)) x = x
      rw [coevAct_tmul, lact_one]
      exact ract_one s.inv x)
    (fun p q x => by
      induction p using TensorProduct.induction_on with
      | zero => simp
      | add p p' hp hp' => simp only [add_mul, map_add, LinearMap.add_apply, hp, hp']
      | tmul a b =>
        induction q using TensorProduct.induction_on with
        | zero => simp
        | add q q' hq hq' => simp only [mul_add, map_add, LinearMap.add_apply, hq, hq']
        | tmul a' b' =>
          rw [Algebra.TensorProduct.tmul_mul_tmul, coevAct_tmul, coevAct_tmul, coevAct_tmul,
            opLin_mul, lact_mul, ract_mul, ract_lact])
    (fun x => one_smul k x)
    (fun x c c' => show (c * c') • x = c' • c • x by rw [mul_comm, mul_smul])
    (fun p x c => (map_smul (coevAct s p) c x).symm)

/-- An element of the context's bimodule as an element of the elbow. -/
noncomputable def evElt : space s.hom ≃ₗ[k] space (evMor s) := LinearEquiv.refl k (space s.hom)

/-- An element of the inverse's bimodule as an element of the turned elbow. -/
noncomputable def coevElt : space s.inv ≃ₗ[k] space (coevMor s) :=
  LinearEquiv.refl k (space s.inv)

@[simp] lemma ract_evElt (m : space s.hom) (a b : A) :
    ract (evMor s) (evElt s m) (a ⊗ₜ b) = evElt s (lact s.hom (opLin A b) (ract s.hom m a)) := rfl

@[simp] lemma lact_evElt (c : k) (m : space s.hom) :
    lact (evMor s) c (evElt s m) = evElt s (c • m) := rfl

@[simp] lemma lact_coevElt (a b : A) (n : space s.inv) :
    lact (coevMor s) (a ⊗ₜ b) (coevElt s n) = coevElt s (lact s.inv a (ract s.inv n (opLin A b))) :=
  rfl

@[simp] lemma ract_coevElt (n : space s.inv) (c : k) :
    ract (coevMor s) (coevElt s n) c = coevElt s (c • n) := rfl

@[reducible]
noncomputable instance genEvMor : Gen (evMor s) where
  carrier := space s.hom
  gen := evElt s

@[reducible]
noncomputable instance genCoevMor : Gen (coevMor s) where
  carrier := space s.inv
  gen := coevElt s

instance isGeneratingEvMor : IsGenerating (evMor s) where
  induction _ _ h x := lact_one (evMor s) x ▸ h 1 x

instance isGeneratingCoevMor : IsGenerating (coevMor s) where
  induction _ _ h x := lact_one (coevMor s) x ▸ h 1 x

end Canon.Alg2

namespace Canon.StellarStructure

open CategoryTheory Bicategory Alg2

variable {k : Type u} [CommRing k] {A : Alg2 k} (S : StellarStructure A)

/-- The isomorphism of a stellar structure on the bimodule of the context, read back in it. -/
noncomputable def flip : space S.context.hom →ₗ[k] space S.context.hom :=
  (toConj S.context).symm.toLinearMap.comp (app S.swap.homIso.hom)

/-- The isomorphism of a stellar structure on the bimodule of the inverse, read back in it. -/
noncomputable def flipInv : space S.context.inv →ₗ[k] space S.context.inv :=
  (toConjInv S.context).symm.toLinearMap.comp (app S.swap.invIso.hom)

lemma toConj_flip (m : space S.context.hom) :
    toConj S.context (S.flip m) = app S.swap.homIso.hom m :=
  (toConj S.context).apply_symm_apply _

lemma toConjInv_flipInv (n : space S.context.inv) :
    toConjInv S.context (S.flipInv n) = app S.swap.invIso.hom n :=
  (toConjInv S.context).apply_symm_apply _

@[simp] lemma flip_flip (m : space S.context.hom) : S.flip (S.flip m) = m := S.swap_swap m

@[simp] lemma flipInv_flipInv (n : space S.context.inv) : S.flipInv (S.flipInv n) = n :=
  S.swap_swap_inv n

/-- `flip` carries the left action to the right one. -/
lemma flip_lact (a : A) (m : space S.context.hom) :
    S.flip (lact S.context.hom (opLin A a) m) = ract S.context.hom (S.flip m) a := by
  apply (toConj S.context).injective
  rw [toConj_flip, app_lact, ← toConj_flip, lact_toConj, LinearEquiv.symm_apply_apply]

/-- `flip` carries the right action to the left one. -/
lemma flip_ract (m : space S.context.hom) (a : A) :
    S.flip (ract S.context.hom m a) = lact S.context.hom (opLin A a) (S.flip m) := by
  apply (toConj S.context).injective
  rw [toConj_flip, app_ract, ← toConj_flip, ract_toConj]

/-- `flipInv` carries the left action to the right one. -/
lemma flipInv_lact (a : A) (n : space S.context.inv) :
    S.flipInv (lact S.context.inv a n) = ract S.context.inv (S.flipInv n) (opLin A a) := by
  apply (toConjInv S.context).injective
  rw [toConjInv_flipInv, app_lact, ← toConjInv_flipInv, lact_toConjInv]

/-- `flipInv` carries the right action to the left one. -/
lemma flipInv_ract (n : space S.context.inv) (a : A) :
    S.flipInv (ract S.context.inv n (opLin A a)) = lact S.context.inv a (S.flipInv n) := by
  apply (toConjInv S.context).injective
  rw [toConjInv_flipInv, app_ract, ← toConjInv_flipInv, ract_toConjInv,
    LinearEquiv.symm_apply_apply]

/-- The pairing into the opposite algebra is the flipped pairing into the algebra. -/
lemma counitPairing_eq (m : space S.context.hom) (n : space S.context.inv) :
    counitPairing S.context m n = opLin A (unitPairing S.context (S.flipInv n) (S.flip m)) := by
  rw [← counitPairing_equivalenceIso S.swap m n, ← toConj_flip, ← toConjInv_flipInv,
    counitPairing_toConj]

end Canon.StellarStructure
