import Canon.Other.Proofs.Lemmas.TQFT.Extended.StellarModel.ZigzagPair

/-!
# The cusps of a stellar algebra

The zigzag of the elbows of a stellar algebra is the identity bimodule: a pair `(m, n)` of elements
of the two bimodules of the context goes to the pairing of the exchanged `n` with `m`.
-/

universe u

namespace Canon.StellarStructure

open CategoryTheory Bicategory MulOpposite Alg2
open Canon.SymmetricMonoidalBicategoryData
open scoped TensorProduct

variable {k : Type u} [CommRing k] {A : Alg2 k} (S : StellarStructure A)

/-- The maps that test the end of a zigzag. -/
abbrev CuspTarget : Type u := space S.context.inv →ₗ[k] A →ₗ[k] A

/-- Left multiplication on the maps that test the end of a zigzag. -/
noncomputable def cuspLeft : A →ₗ[k] S.CuspTarget →ₗ[k] S.CuspTarget :=
  LinearMap.mk₂ k (fun c ψ => ψ.compr₂ (LinearMap.mulLeft k c))
    (fun c c' ψ => by ext; simp [add_mul]) (fun r c ψ => by ext; simp)
    (fun c ψ ψ' => by ext; simp [mul_add]) (fun r c ψ => by ext; simp)

@[simp] lemma cuspLeft_apply (c : A) (ψ : S.CuspTarget) (n : space S.context.inv) (r : A) :
    S.cuspLeft c ψ n r = c * ψ n r := rfl

/-- The evaluation of a zigzag, beside a strand. -/
noncomputable abbrev cuspEv : tensorAlg (tensorAlg A A) A ⟶ tensorAlg (unitAlg k) A :=
  tensorBimodule (evMor S.context) (𝟙 A)

/-- The value of a zigzag on its evaluation. -/
noncomputable def cuspEval :
    space (tensorBimodule (evMor S.context) (𝟙 A)) →ₗ[k] S.CuspTarget :=
  TensorProduct.lift (M := space (evMor S.context)) (N := A) <| LinearMap.mk₂ k
    (fun (m : space (evMor S.context)) (a : A) => S.cuspLeft a
      (((unitPairing S.context).comp S.flipInv).compl₂
        ((ract S.context.hom) ((evElt S.context).symm m))))
    (fun m m' a => by
      refine LinearMap.ext fun n => LinearMap.ext fun r => ?_
      simp only [map_add, LinearMap.add_apply, LinearMap.compl₂_apply, cuspLeft_apply, mul_add])
    (fun r m a => by
      refine LinearMap.ext fun n => LinearMap.ext fun r => ?_
      simp only [map_smul, LinearMap.smul_apply, LinearMap.compl₂_apply, cuspLeft_apply,
        mul_smul_comm])
    (fun m a a' => LinearMap.map_add₂ _ a a' _) (fun r m a => LinearMap.map_smul₂ _ r a _)

lemma cuspEval_tmk (m : space S.context.hom) (a : A) (n : space S.context.inv) (r : A) :
    S.cuspEval (tmk (evMor S.context) (𝟙 A) (evElt S.context m) a) n r =
      a * unitPairing S.context (S.flipInv n) (ract S.context.hom m r) := rfl

lemma cuspEval_lact (b : tensorAlg (unitAlg k) A)
    (x : space (tensorBimodule (evMor S.context) (𝟙 A))) :
    S.cuspEval (lact _ b x) = S.cuspLeft (leftUnitEquiv A b) (S.cuspEval x) := by
  induction b using TensorProduct.induction_on with
  | zero => simp
  | add b b' hb hb' => simp only [map_add, LinearMap.add_apply, hb, hb']
  | tmul c a =>
    induction x using tmk_induction with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul m a' =>
      obtain ⟨m, rfl⟩ := (evElt S.context).surjective m
      refine LinearMap.ext fun n => LinearMap.ext fun r => ?_
      rw [cuspLeft_apply]
      show S.cuspEval (tmk _ _ (lact (evMor S.context) c (evElt S.context m)) (lact (𝟙 A) a a'))
        n r = _
      rw [lact_evElt]
      refine (S.cuspEval_tmk _ _ n r).trans (Eq.trans ?_
        (congrArg (leftUnitEquiv A (c ⊗ₜ[k] a) * ·) (S.cuspEval_tmk m a' n r)).symm)
      show (a * (show A from a')) * _ = (c • a) * _
      simp only [map_smul, LinearMap.smul_apply, mul_smul_comm, smul_mul_assoc]
      exact congrArg (c • ·) (mul_assoc a (show A from a') _)

/-- The value of a zigzag after its coevaluation. -/
noncomputable def cuspTail :
    space (cuspAssoc A ≫ S.cuspEv ≫ cuspUnitor A)
      →ₗ[k] S.CuspTarget :=
  descPre (k := k) (X := S.CuspTarget) (h := (assocEquiv A A A).symm.toAlgHom)
      (g := S.cuspEv ≫ cuspUnitor A)
    (descPost (f := S.cuspEv) (h := (leftUnitEquiv A).toAlgHom) (X := S.CuspTarget)
    S.cuspLeft (fun c c' ψ => LinearMap.ext fun n => LinearMap.ext fun r => by simp [mul_assoc])
    S.cuspEval S.cuspEval_lact)

lemma cuspTail_mk (c : A) (m : space S.context.hom) (a : A) (z : tensorAlg (tensorAlg A A) A)
    (n : space S.context.inv) (r : A) :
    S.cuspTail (cmk (cuspAssoc A) (S.cuspEv ≫ cuspUnitor A) (cmk S.cuspEv (cuspUnitor A) c
        (tmk (evMor S.context) (𝟙 A) (evElt S.context m) a)) z) n r =
      c * S.cuspEval (ract (tensorBimodule (evMor S.context) (𝟙 A))
        (tmk (evMor S.context) (𝟙 A) (evElt S.context m) a) z) n r := by
  refine congrArg (fun φ : S.CuspTarget => φ n r)
    (a₂ := S.cuspLeft c (S.cuspEval (ract (tensorBimodule (evMor S.context) (𝟙 A))
      (tmk (evMor S.context) (𝟙 A) (evElt S.context m) a) z))) ?_
  refine (descPre_cmk _ _ _).trans ?_
  refine (congrArg _ (ract_cmk S.cuspEv (cuspUnitor A) _ _ _)).trans ?_
  exact descPost_cmk _ _ _ _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The tail of a zigzag is balanced against the coevaluation. -/
lemma cuspTail_ract
    (u : space (cuspAssoc A ≫ S.cuspEv ≫ cuspUnitor A))
    (p : A) (q t : A) (n : space S.context.inv) (r : A) :
    S.cuspTail (ract _ u (p ⊗ₜ (q ⊗ₜ t))) n r =
      S.cuspTail u (lact S.context.inv q (ract S.context.inv n (opLin A t))) (p * r) := by
  induction u using cmk_induction with
  | zero => simp
  | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
  | tmul w z =>
    induction w using cmk_induction with
    | zero => simp
    | add w w' hw hw' => simp only [map_add, LinearMap.add_apply, hw, hw']
    | tmul c x =>
      induction x using tmk_induction with
      | zero => simp
      | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
      | tmul m a =>
        obtain ⟨m, rfl⟩ := (evElt S.context).surjective m
        rw [ract_cmk]
        refine (S.cuspTail_mk c m a _ n r).trans ?_
        refine Eq.trans ?_ (S.cuspTail_mk c m a z _ _).symm
        refine congrArg ((show A from c) * ·) ?_
        refine (congrArg (fun x => S.cuspEval x n r)
            (ract_mul (tensorBimodule (evMor S.context) (𝟙 A))
          (tmk (evMor S.context) (𝟙 A) (evElt S.context m) a)
          (show tensorAlg (tensorAlg A A) A from z)
          ((assocEquiv A A A).symm (p ⊗ₜ (q ⊗ₜ t))))).trans ?_
        generalize ract (tensorBimodule (evMor S.context) (𝟙 A))
          (tmk (evMor S.context) (𝟙 A) (evElt S.context m) a) z = x
        induction x using tmk_induction with
        | zero => simp
        | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
        | tmul m a =>
          obtain ⟨m, rfl⟩ := (evElt S.context).surjective m
          show S.cuspEval (ract (tensorBimodule (evMor S.context) (𝟙 A)) _ ((p ⊗ₜ q) ⊗ₜ t)) n r = _
          rw [ract_tmk, ract_evElt, cuspEval_tmk, cuspEval_tmk, ract_id, flipInv_lact,
            flipInv_ract, unitPairing_balance, ract_lact, ract_mul, unitPairing_lact]
          exact mul_assoc (show A from a) t _

set_option backward.isDefEq.respectTransparency false in
/-- The value of a zigzag after its right unitor. -/
noncomputable def cuspHead : space (cuspAssoc A ≫ S.cuspEv ≫ cuspUnitor A) →ₗ[k]
    space (tensorBimodule (𝟙 A) (coevMor S.context)) →ₗ[k] A :=
  LinearMap.mk₂ k
    (fun u t => TensorProduct.lift (M := A) (N := space S.context.inv) (S.cuspTail u).flip t)
    (fun u u' t => by
      rw [map_add]
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul r n => rfl
      | add t t' ht ht' => simp only [map_add, ht, ht']; abel)
    (fun c u t => by
      rw [map_smul]
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul r n => rfl
      | add t t' ht ht' => simp only [map_add, ht, ht', smul_add])
    (fun u t t' => map_add _ t t') (fun c u t => map_smul _ c t)

lemma cuspHead_tmk (u : space (cuspAssoc A ≫ S.cuspEv ≫ cuspUnitor A)) (r : A)
    (n : space S.context.inv) :
    S.cuspHead u (tmk (𝟙 A) (coevMor S.context) r (coevElt S.context n)) = S.cuspTail u n r := rfl

lemma cuspHead_balance (u : space (cuspAssoc A ≫ S.cuspEv ≫ cuspUnitor A))
    (z : tensorAlg A (tensorAlg A A)) (t : space (tensorBimodule (𝟙 A) (coevMor S.context))) :
    S.cuspHead (ract _ u z) t = S.cuspHead u (lact _ z t) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z z' hz hz' => simp only [map_add, LinearMap.add_apply, hz, hz']
  | tmul p w =>
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add w w' hw hw' =>
      simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, hw, hw']
    | tmul q v =>
      induction t using tmk_induction with
      | zero => simp
      | add t t' ht ht' => simp only [map_add, ht, ht']
      | tmul r n =>
        obtain ⟨n, rfl⟩ := (coevElt S.context).surjective n
        exact S.cuspTail_ract u p q v n r

/-- The zigzag of a stellar algebra, mapped to the algebra. -/
noncomputable def cuspMap : space (zigzagFst (evMor S.context) (coevMor S.context)) →ₗ[k] A :=
  descPre (h := (rightUnitEquiv A).toAlgHom)
    (g := tensorBimodule (𝟙 A) (coevMor S.context) ≫ cuspAssoc A ≫ S.cuspEv ≫ cuspUnitor A)
    (cdesc (f := tensorBimodule (𝟙 A) (coevMor S.context))
      (g := cuspAssoc A ≫ S.cuspEv ≫ cuspUnitor A) S.cuspHead S.cuspHead_balance)

/-- The pair of elements of the two bimodules in the zigzag. -/
noncomputable abbrev cuspElt (m : space S.context.hom) (n : space S.context.inv) :
    space (zigzagFst (evMor S.context) (coevMor S.context)) :=
  Gen.gen (M := zigzagFst (evMor S.context) (coevMor S.context))
    ((((⟨⟩, (m, ⟨⟩)), ⟨⟩), (⟨⟩, n)), ⟨⟩)

set_option backward.isDefEq.respectTransparency false in
lemma cuspMap_cuspElt (m : space S.context.hom) (n : space S.context.inv) :
    S.cuspMap (S.cuspElt m n) = unitPairing S.context (S.flipInv n) m := by
  refine (descPre_cmk _ _ _).trans ?_
  refine (congrArg (cdesc S.cuspHead S.cuspHead_balance)
    ((congrArg (ract _ _) (pt_ofAlgHom _)).trans (ract_one _ _))).trans ?_
  refine (cdesc_cmk _ _ _ _ _ _).trans ?_
  refine (S.cuspHead_tmk _ _ _).trans ?_
  refine (S.cuspTail_mk 1 m 1 1 n 1).trans ?_
  rw [one_mul, ract_one, cuspEval_tmk, one_mul, ract_one]

set_option backward.isDefEq.respectTransparency false in
/-- The tail of a zigzag commutes with the left action. -/
lemma cuspTail_lact (b : A) (u : space (cuspAssoc A ≫ S.cuspEv ≫ cuspUnitor A)) :
    S.cuspTail (lact _ b u) = S.cuspLeft b (S.cuspTail u) := by
  unfold cuspTail
  refine descPre_lact (X := S.CuspTarget) _ b (S.cuspLeft b) (fun x => ?_) u
  induction x using cmk_induction with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, hx, hx']
  | tmul c x =>
    rw [lact_cmk]
    refine (descPost_cmk _ _ _ _ _ _).trans ?_
    refine Eq.trans ?_ (congrArg (S.cuspLeft b) (descPost_cmk _ _ _ _ _ _)).symm
    exact LinearMap.ext fun n => LinearMap.ext fun r => mul_assoc b (show A from c) _

set_option backward.isDefEq.respectTransparency false in
/-- The tail of a zigzag carries a product in the free strand to the product of the values. -/
lemma cuspTail_mul (u : space (cuspAssoc A ≫ S.cuspEv ≫ cuspUnitor A))
    (n : space S.context.inv) (r a : A) :
    S.cuspTail u n (r * a) = S.cuspTail u n r * a := by
  induction u using cmk_induction with
  | zero => simp
  | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv, add_mul]
  | tmul w z =>
    induction w using cmk_induction with
    | zero => simp
    | add w w' hw hw' => simp only [map_add, LinearMap.add_apply, hw, hw', add_mul]
    | tmul c x =>
      induction x using tmk_induction with
      | zero => simp
      | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx', add_mul]
      | tmul m a' =>
        obtain ⟨m, rfl⟩ := (evElt S.context).surjective m
        refine (S.cuspTail_mk c m a' z n (r * a)).trans ?_
        refine Eq.trans ?_ (congrArg (· * a) (S.cuspTail_mk c m a' z n r)).symm
        generalize ract (tensorBimodule (evMor S.context) (𝟙 A))
          (tmk (evMor S.context) (𝟙 A) (evElt S.context m) a') z = y
        induction y using tmk_induction with
        | zero => simp
        | add y y' hy hy' =>
          simp only [map_add, LinearMap.add_apply, mul_add, hy, hy', add_mul]
        | tmul m' a'' =>
          obtain ⟨m', rfl⟩ := (evElt S.context).surjective m'
          rw [cuspEval_tmk, cuspEval_tmk, ract_mul, unitPairing_ract]
          simp only [mul_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The value of a zigzag commutes with the left action. -/
lemma cuspMap_lact (b : A) (z : space (zigzagFst (evMor S.context) (coevMor S.context))) :
    S.cuspMap (lact _ b z) = b * S.cuspMap z := by
  unfold cuspMap
  refine descPre_lact (X := A) _ b (LinearMap.mulLeft k b) (fun x => ?_) z
  induction x using cmk_induction with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, hx, hx']
  | tmul u t =>
    rw [lact_cmk]
    refine (cdesc_cmk _ _ _ _ _ _).trans ?_
    refine Eq.trans ?_ (congrArg (LinearMap.mulLeft k b) (cdesc_cmk _ _ _ _ _ _)).symm
    induction t using tmk_induction with
    | zero => simp
    | add t t' ht ht' => simp only [map_add, ht, ht']
    | tmul r n =>
      obtain ⟨n, rfl⟩ := (coevElt S.context).surjective n
      exact LinearMap.congr_fun₂ (S.cuspTail_lact b u) n r

set_option backward.isDefEq.respectTransparency false in
/-- The value of a zigzag commutes with the right action. -/
lemma cuspMap_ract (z : space (zigzagFst (evMor S.context) (coevMor S.context))) (a : A) :
    S.cuspMap (ract _ z a) = S.cuspMap z * a := by
  unfold cuspMap
  refine descPre_ract (X := A) _ a (LinearMap.mulRight k a) (fun x => ?_) z
  induction x using cmk_induction with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul u t =>
    rw [ract_cmk]
    refine (cdesc_cmk _ _ _ _ _ _).trans ?_
    refine Eq.trans ?_ (congrArg (LinearMap.mulRight k a) (cdesc_cmk _ _ _ _ _ _)).symm
    induction t using tmk_induction with
    | zero => simp
    | add t t' ht ht' => simp only [map_add, LinearMap.add_apply, ht, ht']
    | tmul r n =>
      obtain ⟨n, rfl⟩ := (coevElt S.context).surjective n
      show S.cuspHead u (ract (tensorBimodule (𝟙 A) (coevMor S.context)) _
        (a ⊗ₜ[k] (1 : k))) = S.cuspTail u n r * a
      rw [ract_tmk, ract_coevElt, ract_id, one_smul]
      exact S.cuspTail_mul u n r a

set_option backward.isDefEq.respectTransparency false in
/-- The pair in a zigzag is balanced. -/
lemma cuspElt_balance (a : A) (m : space S.context.hom) (n : space S.context.inv) :
    S.cuspElt (lact S.context.hom (opLin A a) m) n = S.cuspElt m (lact S.context.inv a n) := by
  have h := zigzagEltMap_balance (M := evMor S.context) (N := coevMor S.context) a
    (coevElt S.context n) (evElt S.context m)
  rw [ract_evElt, lact_coevElt, ract_one] at h
  exact h.trans (congrArg (fun x => S.cuspElt m (lact S.context.inv a x))
    (ract_one S.context.inv n))

set_option backward.isDefEq.respectTransparency false in
/-- The left action on a pair in a zigzag. -/
lemma lact_cuspElt (b : A) (m : space S.context.hom) (n : space S.context.inv) :
    lact _ b (S.cuspElt m n) = S.cuspElt m (ract S.context.inv n (opLin A b)) := by
  have h := lact_zigzagEltMap (M := evMor S.context) (N := coevMor S.context) b
    (coevElt S.context n) (evElt S.context m)
  rw [lact_coevElt] at h
  exact h.trans (congrArg (fun x => S.cuspElt m x) (lact_one S.context.inv _))

/-- The pairs in a zigzag, as a bilinear map. -/
noncomputable def cuspEltMap :
    space S.context.inv →ₗ[k] space S.context.hom →ₗ[k]
      space (zigzagFst (evMor S.context) (coevMor S.context)) :=
  (zigzagEltMap (evMor S.context) (coevMor S.context)).compl₁₂
    ((coevElt S.context).toLinearMap.comp S.flipInv) (evElt S.context).toLinearMap

/-- The birth of a zigzag, as a linear map. -/
noncomputable def cuspInvMap :
    space (S.context.hom ≫ S.context.inv) →ₗ[k]
      space (zigzagFst (evMor S.context) (coevMor S.context)) :=
  cdesc (f := S.context.hom) (g := S.context.inv) S.cuspEltMap fun n b m => by
    obtain ⟨a, rfl⟩ := (opLin A).surjective b
    show S.cuspElt m (S.flipInv (ract S.context.inv n (opLin A a))) =
      S.cuspElt (lact S.context.hom (opLin A a) m) (S.flipInv n)
    rw [S.flipInv_ract, S.cuspElt_balance]

@[simp] lemma cuspInvMap_cmk (n : space S.context.inv) (m : space S.context.hom) :
    S.cuspInvMap (cmk S.context.hom S.context.inv n m) = S.cuspElt m (S.flipInv n) :=
  cdesc_cmk _ _ _ _ _ _

/-- The two maps between a zigzag and the algebra are inverse on the algebra. -/
lemma cuspMap_cuspInvMap (x : space (S.context.hom ≫ S.context.inv)) :
    S.cuspMap (S.cuspInvMap x) = app S.context.unit.inv x := by
  induction x using cmk_induction with
  | zero => simp only [map_zero]; rfl
  | add x y hx hy => simp only [map_add, hx, hy]; rfl
  | tmul n m =>
    rw [cuspInvMap_cmk, cuspMap_cuspElt, flipInv_flipInv]
    rfl

/-- The death of a zigzag is invertible. -/
lemma cuspMap_bijective : Function.Bijective S.cuspMap := by
  have hsurj : Function.Surjective S.cuspInvMap := fun z => by
    refine IsGenerating.induction (M := zigzagFst (evMor S.context) (coevMor S.context))
      (motive := fun z => ∃ x, S.cuspInvMap x = z) ⟨0, map_zero _⟩ ?_ (fun b t => ?_) z
    · rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, map_add _ x y⟩
    · obtain ⟨⟨⟨⟨⟨⟩, m, ⟨⟩⟩, ⟨⟩⟩, ⟨⟩, n⟩, ⟨⟩⟩ := t
      refine ⟨cmk S.context.hom S.context.inv
        (S.flipInv (ract S.context.inv n (opLin A b))) m, ?_⟩
      rw [cuspInvMap_cmk, flipInv_flipInv]
      exact (S.lact_cuspElt b m n).symm
  refine ⟨fun z z' h => ?_, fun a => ⟨S.cuspInvMap (app S.context.unit.hom a), ?_⟩⟩
  · obtain ⟨x, rfl⟩ := hsurj z
    obtain ⟨y, rfl⟩ := hsurj z'
    rw [cuspMap_cuspInvMap, cuspMap_cuspInvMap] at h
    exact congrArg S.cuspInvMap ((app_hom_app_inv S.context.unit x).symm.trans
      ((congrArg (app S.context.unit.hom) h).trans (app_hom_app_inv S.context.unit y)))
  · exact (S.cuspMap_cuspInvMap _).trans (app_inv_app_hom S.context.unit a)

/-- The cusps of a stellar algebra. -/
noncomputable def cuspIso : zigzagFst (evMor S.context) (coevMor S.context) ≅ 𝟙 A :=
  isoMk (N := 𝟙 A) (LinearEquiv.ofBijective S.cuspMap S.cuspMap_bijective)
    (fun b z => (S.cuspMap_lact b z).trans (lact_id b _).symm)
    fun z a => (S.cuspMap_ract z a).trans (ract_id _ a).symm

lemma app_cuspIso_hom_cuspElt (m : space S.context.hom) (n : space S.context.inv) :
    app S.cuspIso.hom (S.cuspElt m n) = unitPairing S.context (S.flipInv n) m :=
  S.cuspMap_cuspElt m n

lemma app_cuspIso_inv (a : A) :
    app S.cuspIso.inv a = S.cuspInvMap (app S.context.unit.hom a) :=
  (LinearEquiv.ofBijective S.cuspMap S.cuspMap_bijective).symm_apply_eq.2
    ((S.cuspMap_cuspInvMap _).trans (app_inv_app_hom S.context.unit a)).symm

end Canon.StellarStructure
