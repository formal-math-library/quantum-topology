/-
Tests for the tensor functors of p-DG bimodules.
-/
import Canon.Lemmas.Checks.PDG.TwistedBimodule
import Canon.Lemmas.PDG.Derived.Regular
import Canon.Lemmas.PDG.InductionAdjunction
import Canon.Published5.PDGTensor

/-!
# Tests for the tensor functors of p-DG bimodules

A bimodule is a graded module with a left and a right action that commute and obey the Leibniz rule.
The tensor product has the relations, degrees and differential of the source and represents the
balanced pairings, and `X ⊗_B B` is `X`.  For the bimodule `A`, on which `B` acts by a morphism, it
is the tensor product of induction; tensoring with `A` over `A` changes nothing.
-/

noncomputable section

open CategoryTheory MulOpposite TensorProduct

namespace Published5.PDG

open _root_.PDG

namespace TensorSanity

universe u

section Laws

variable {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A B : Alg k p δ}
  (X : Bimodule A B) (N : Mod B)

/-- The product `a x` in a bimodule. -/
def lact (a : A.carrier) (x : X.carrier) : X.carrier :=
  inl A (opposite B) a • x

/-- The product `x b` in a bimodule. -/
def ract (x : X.carrier) (b : B.carrier) : X.carrier :=
  inr A (opposite B) (op b) • x

/-- Law. In a bimodule `(a x) b = a (x b)` and `(x b) b' = x (b b')`. -/
theorem bimodule_assoc (a : A.carrier) (b b' : B.carrier) (x : X.carrier) :
    ract X (lact X a x) b = lact X a (ract X x b) ∧ ract X (ract X x b) b' = ract X x (b * b') :=
  ⟨(smul_smul _ _ x).trans ((congrArg (· • x) (inl_mul_inr (B := opposite B) a (op b)).symm).trans
      (smul_smul _ _ x).symm),
    (smul_smul _ _ x).trans (congrArg (· • x) (map_mul (inr A (opposite B)) (op b') (op b)).symm)⟩

/-- Law. The differential of a bimodule obeys the Leibniz rule on both sides. -/
theorem bimodule_leibniz (a : A.carrier) (b : B.carrier) (x : X.carrier) :
    X.d (lact X a x) = lact X (A.d a) x + lact X a (X.d x) ∧
      X.d (ract X x b) = ract X (X.d x) b + ract X x (B.d b) :=
  ⟨(X.leibniz _ x).trans (congrArg (· • x + _) (d_inl (B := opposite B) a)),
    (X.leibniz _ x).trans ((congrArg (· • x + _) (d_inr (B := opposite B) (op b))).trans
      (add_comm _ _))⟩

/-- Give-back. A graded module with a left and a right action that commute and obey the Leibniz rule
is a bimodule with these actions. -/
theorem exists_bimodule (Y : Checks.PDGBimodule.Bimodule A B) :
    ∃ (X : Bimodule A B) (e : Y.carrier ≃ₗ[k] X.carrier),
      (∀ (a : A.carrier) y, e (a • y) = lact X a (e y)) ∧
        (∀ (b : B.carrier) y, e (op b • y) = ract X (e y) b) ∧
          (∀ y, e (Y.d y) = X.d (e y)) ∧ ∀ i y, e y ∈ X.grading i ↔ y ∈ Y.grading i := by
  have := Y.isScalarTowerRight
  let V : Mod A :=
    { carrier := Y.carrier
      isModule := Y.isModuleLeft
      isScalarTower := Y.isScalarTowerLeft
      grading := Y.grading
      d := Y.d
      isInternal := Y.isInternal
      smul_mem := fun _ _ _ _ ha hy => Y.smul_mem_left ha hy
      map_mem := Y.map_mem
      leibniz := Y.leibniz_left
      pow_eq_zero := Y.pow_eq_zero }
  let ρ : B.carrierᵐᵒᵖ →ₐ[k] Module.End k Y.carrier := Algebra.lsmul k k Y.carrier
  have hρ (a : A.carrier) (b : B.carrierᵐᵒᵖ) (y : Y.carrier) : a • ρ b y = ρ b (a • y) :=
    smul_comm a b y
  refine ⟨ofRightAction V ρ hρ ?_ (fun b y => ?_),
    LinearEquiv.refl k Y.carrier, fun a y => (congrArg (fun f => a • f y) (map_one ρ)).symm,
    fun b y => (one_smul A.carrier (ρ (op b) y)).symm, fun _ => rfl, fun _ _ => Iff.rfl⟩
  · rintro i j _ ⟨b, hb, rfl⟩ y hy
    exact add_comm j i ▸ Y.smul_mem_right hb hy
  · exact (Y.leibniz_right b.unop y).trans (add_comm _ _)

/-- Give-back. Every bimodule is of this kind. -/
theorem exists_twoSided (X : Bimodule A B) :
    ∃ (Y : Checks.PDGBimodule.Bimodule A B) (e : Y.carrier ≃ₗ[k] X.carrier),
      (∀ (a : A.carrier) y, e (a • y) = lact X a (e y)) ∧
        (∀ (b : B.carrier) y, e (op b • y) = ract X (e y) b) ∧
          (∀ y, e (Y.d y) = X.d (e y)) ∧ ∀ i y, e y ∈ X.grading i ↔ y ∈ Y.grading i :=
  letI : _root_.Module A.carrier X.carrier := _root_.Module.compHom _ (inl A (opposite B)).toRingHom
  letI : _root_.Module B.carrierᵐᵒᵖ X.carrier :=
    _root_.Module.compHom _ (inr A (opposite B)).toRingHom
  haveI : IsScalarTower k A.carrier X.carrier := ⟨fun r a x =>
    (congrArg (· • x) (map_smul (inl A (opposite B)) r a)).trans (smul_assoc r _ x)⟩
  haveI : IsScalarTower k B.carrierᵐᵒᵖ X.carrier := ⟨fun r b x =>
    (congrArg (· • x) (map_smul (inr A (opposite B)) r b)).trans (smul_assoc r _ x)⟩
  haveI : SMulCommClass A.carrier B.carrierᵐᵒᵖ X.carrier := ⟨fun a b x =>
    (bimodule_assoc X a b.unop 1 x).1.symm⟩
  ⟨{ carrier := X.carrier
     grading := X.grading
     d := X.d
     isInternal := X.isInternal
     smul_mem_left := fun _ _ _ _ ha hx => X.smul_mem (inl_mem ha) hx
     smul_mem_right := fun i j b _ hb hx => add_comm i j ▸
       X.smul_mem (inr_mem (show op b ∈ (opposite B).grading i from ⟨b, hb, rfl⟩)) hx
     map_mem := X.map_mem
     leibniz_left := fun a x => (bimodule_leibniz X a 1 x).1
     leibniz_right := fun b x => (bimodule_leibniz X 1 b x).2
     pow_eq_zero := X.pow_eq_zero }, LinearEquiv.refl k X.carrier, fun _ _ => rfl, fun _ _ => rfl,
    fun _ => rfl, fun _ _ => Iff.rfl⟩

/-- Law. In `X ⊗_B N` one has `x b ⊗ n = x ⊗ b n`, and `A` acts on the left factor. -/
theorem tensor_relations (a : A.carrier) (b : B.carrier) (x : X.carrier) (n : N.carrier) :
    tmul X N (ract X x b) n = tmul X N x (b • n) ∧
      (a • tmul X N x n : ((tensorFunctor.obj X).obj N).carrier) = tmul X N (lact X a x) n :=
  ⟨(tmul_smul b x n).symm, rfl⟩

/-- Value. The differential is `∂ (x ⊗ n) = ∂ x ⊗ n + x ⊗ ∂ n`. -/
theorem tensor_d (x : X.carrier) (n : N.carrier) :
    ((tensorFunctor.obj X).obj N).d (tmul X N x n) = tmul X N (X.d x) n + tmul X N x (N.d n) :=
  rfl

/-- Value. Degrees add. -/
theorem tensor_degree {i j : ℤ} {x : X.carrier} {n : N.carrier} (hx : x ∈ X.grading i)
    (hn : n ∈ N.grading j) : tmul X N x n ∈ ((tensorFunctor.obj X).obj N).grading (i + j) :=
  tmul_mem hx hn

/-- Value. Morphisms act factor by factor. -/
theorem tensor_map {X' : Bimodule A B} {N' : Mod B} (μ : X ⟶ X') (f : N ⟶ N') (x : X.carrier)
    (n : N.carrier) :
    ((tensorFunctor.obj X).map f).toLinearMap (tmul X N x n) = tmul X N' x (f.toLinearMap n) ∧
      ((tensorFunctor.map μ).app N).toLinearMap (tmul X N x n) = tmul X' N (μ.toLinearMap x) n :=
  ⟨rfl, rfl⟩

/-- Property. Morphisms out of `X ⊗_B N` are the balanced pairings that are linear over `A`, add
degrees and obey the Leibniz rule. -/
theorem tensor_universal {M : Mod A} (f : X.carrier →ₗ[k] N.carrier →ₗ[k] M.carrier) :
    (∃! g : (tensorFunctor.obj X).obj N ⟶ M, ∀ x n, g.toLinearMap (tmul X N x n) = f x n) ↔
      (∀ b x n, f (ract X x b) n = f x (b • n)) ∧ (∀ a x n, f (lact X a x) n = a • f x n) ∧
        (∀ i j, ∀ x ∈ X.grading i, ∀ n ∈ N.grading j, f x n ∈ M.grading (i + j)) ∧
          ∀ x n, M.d (f x n) = f (X.d x) n + f x (N.d n) := by
  refine ⟨fun ⟨g, hg, _⟩ => ⟨fun b x n => ?_, fun a x n => ?_, fun i j x hx n hn => ?_,
    fun x n => ?_⟩, fun ⟨hB, hA, hdeg, hd⟩ => ⟨tensorDesc f hB hA hdeg fun x n => (hd x n).symm,
      fun _ _ => rfl, fun g hg => tensor_hom_ext hg⟩⟩
  · rw [← hg, ← hg, (tensor_relations X N 1 b x n).1]
  · exact (hg _ n).symm.trans ((g.toLinearMap.map_smul a (tmul X N x n)).trans
      (congrArg (a • ·) (hg x n)))
  · exact hg x n ▸ g.map_mem _ _ (tensor_degree X N hx hn)
  · exact (congrArg M.d (hg x n)).symm.trans ((g.map_d (tmul X N x n)).symm.trans
      ((map_add g.toLinearMap _ _).trans (congrArg₂ (· + ·) (hg _ n) (hg x _))))

/-- The map `x ⊗ b ↦ x b`. -/
def ractLift : (tensor X (Mod.regular B)).carrier →ₗ[k] X.carrier :=
  tensorLift ((actions X).rsmul.toLinearMap ∘ₗ (opLinearEquiv k).toLinearMap).flip
    fun b x c => (bimodule_assoc X 1 b c x).2

/-- Value. The tensor product `X ⊗_B B` is `X`: the map `x ⊗ b ↦ x b` is bijective, linear over `A`
and compatible with the differentials and the degrees. -/
theorem tensor_regular : ∃ e : (tensor X (Mod.regular B)).carrier ≃ₗ[k] X.carrier,
    (∀ x (b : B.carrier), e (tmul X (Mod.regular B) x b) = ract X x b) ∧
      (∀ (a : A.carrier) z, e (a • z) = lact X a (e z)) ∧
        (∀ z, e ((tensor X (Mod.regular B)).d z) = X.d (e z)) ∧
          ∀ i z, e z ∈ X.grading i ↔ z ∈ (tensor X (Mod.regular B)).grading i := by
  let t : X.carrier →ₗ[k] B.carrier →ₗ[k] (tensor X (Mod.regular B)).carrier :=
    tmul X (Mod.regular B)
  have h1 (x : X.carrier) (b : B.carrier) : t (ract X x b) 1 = t x b :=
    (tensor_relations X (Mod.regular B) 1 b x (1 : B.carrier)).1.trans
      (congrArg (t x) (mul_one b))
  have h2 (z) : t (ractLift X z) 1 = z := LinearMap.congr_fun
    (tensor_ext (f := t.flip 1 ∘ₗ ractLift X) (g := LinearMap.id) h1) z
  refine ⟨LinearEquiv.ofBijective (ractLift X) ⟨Function.LeftInverse.injective (g := (t · 1)) h2,
    fun x => ⟨t x 1, (congrArg (· • x) (map_one (inr A (opposite B)))).trans (one_smul _ x)⟩⟩,
    fun _ _ => rfl, fun a => LinearMap.congr_fun (tensor_ext
      (f := ractLift X ∘ₗ Algebra.lsmul k k _ a)
      (g := (actions X).lsmul a ∘ₗ ractLift X) fun x b => (bimodule_assoc X a b 1 x).1),
    LinearMap.congr_fun (tensor_ext (f := ractLift X ∘ₗ (tensor X (Mod.regular B)).d)
      (g := X.d ∘ₗ ractLift X) fun x b => (map_add (ractLift X) (t (X.d x) b) (t x (B.d b))).trans
        (bimodule_leibniz X 1 b x).2.symm), fun i z => ⟨fun h => ?_, tensor_map_mem (ractLift X)
      fun i j hij x hx b hb => ?_⟩⟩
  · have := tmul_mem (N := Mod.regular B) h B.isPDGAlgebra.graded.one_mem
    rw [add_zero] at this
    exact h2 z ▸ this
  · rw [← hij, add_comm]
    exact X.smul_mem (inr_mem (show op b ∈ (opposite B).grading j from ⟨b, hb, rfl⟩)) hx

end Laws

section Along

variable {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A B : Alg k p δ}
  (φ : PDG.AlgHom B A) (h1 : φ.toNonUnitalAlgHom 1 = 1)

/-- Example. The algebra `A` as a bimodule, on which `B` acts from the right by a morphism `φ`. -/
def along : Bimodule A B :=
  ofRightAction (Mod.regular A)
    ((Algebra.lsmul k k A.carrier : A.carrierᵐᵒᵖ →ₐ[k] Module.End k A.carrier).comp
      (AlgHom.op (φ.toUnital h1)))
    (fun (a : A.carrier) b (c : A.carrier) => (mul_assoc a c (φ.toNonUnitalAlgHom b.unop)).symm)
    (fun i j _ ⟨b, hb, e⟩ (c : A.carrier) hc => by
      rw [← e, add_comm]
      exact A.isPDGAlgebra.graded.mul_mem hc (φ.map_mem i b hb))
    fun b (c : A.carrier) => (A.isPDGAlgebra.leibniz c (φ.toNonUnitalAlgHom b.unop)).trans
      ((add_comm _ _).trans (congrArg (c * · + _) (φ.map_d b.unop).symm))

/-- The vector `a ⊗ n`. -/
def alongTmul (N : Mod B) : A.carrier →ₗ[k] N.carrier →ₗ[k] (tensor (along φ h1) N).carrier :=
  tmul (along φ h1) N

/-- It obeys the relation `a φ(b) ⊗ n = a ⊗ b n`. -/
theorem alongTmul_mul (N : Mod B) (a : A.carrier) (b : B.carrier) (n : N.carrier) :
    alongTmul φ h1 N (a * φ.toNonUnitalAlgHom b) n = alongTmul φ h1 N a (b • n) :=
  (congrArg (alongTmul φ h1 N · n) (one_mul (a * φ.toNonUnitalAlgHom b)).symm).trans
    (tmul_smul (X := along φ h1) b a n).symm

/-- The algebra acts on the left factor. -/
theorem smul_alongTmul (N : Mod B) (a c : A.carrier) (n : N.carrier) :
    a • alongTmul φ h1 N c n = alongTmul φ h1 N (a * c) n :=
  congrArg (alongTmul φ h1 N · n) (congrArg (a * ·) ((congrArg (c * ·) h1).trans (mul_one c)))

/-- The map `n ↦ 1 ⊗ n`. -/
def alongUnit (N : Mod B) : N ⟶ (tensor (along φ h1) N).restrict φ where
  toLinearMap :=
    { toFun := fun n => ⟨alongTmul φ h1 N 1 n,
        (congrArg (· • alongTmul φ h1 N 1 n) h1).trans (one_smul A.carrier _)⟩
      map_add' := fun _ _ => Subtype.ext (map_add (alongTmul φ h1 N 1) _ _)
      map_smul' := fun b n => Subtype.ext ((alongTmul_mul φ h1 N 1 b n).symm.trans
        ((congrArg (alongTmul φ h1 N · n) ((one_mul _).trans (mul_one _).symm)).trans
          (smul_alongTmul φ h1 N _ 1 n).symm)) }
  map_mem i n hn := by
    have h := tmul_mem (X := along φ h1) A.isPDGAlgebra.graded.one_mem hn
    rw [zero_add] at h
    exact h
  map_d n := Subtype.ext (by
    have h : alongTmul φ h1 N (A.d 1) n = 0 := by
      rw [d_one, map_zero, LinearMap.zero_apply]
    exact ((congrArg (· + alongTmul φ h1 N 1 (N.d n)) h).trans (zero_add _)).symm)

/-- Give-back. For this bimodule the tensor functor is the tensor product `A ⊗_B -` of induction. -/
theorem tensorFunctor_along :
    Nonempty (tensorFunctor.obj (along φ h1) ≅ inductionTensor φ) := by
  let F (N : Mod B) : tensor (along φ h1) N ⟶ N.induce φ := tensorDesc
    ((TensorProduct.mk k A.carrier N.carrier).compr₂ (N.inductionMk φ))
    (fun b (a : A.carrier) n => (congrArg (fun c => N.inductionMk φ (c ⊗ₜ[k] n))
      (one_mul (a * φ.toNonUnitalAlgHom b))).trans (AlgHom.mk_mul_tmul φ N a b n))
    (fun a (c : A.carrier) n => (congrArg (fun c => N.inductionMk φ (c ⊗ₜ[k] n))
      (congrArg (a * ·) ((congrArg (c * ·) h1).trans (mul_one c)))).trans
        (AlgHom.smul_indTmul φ N a c n).symm)
    (fun _ _ _ ha _ hn => ⟨_, Submodule.tmul_mem_tensorGrading ha hn, rfl⟩)
    fun _ _ => (map_add (N.inductionMk φ) _ _).symm
  have h (N : Mod B) (a : A.carrier) (n : N.carrier) :
      a • alongTmul φ h1 N 1 n = alongTmul φ h1 N a n :=
    (smul_alongTmul φ h1 N a 1 n).trans (congrArg (alongTmul φ h1 N · n) (mul_one a))
  refine ⟨NatIso.ofComponents (fun N => ⟨F N, AlgHom.indUncurry φ (alongUnit φ h1 N),
    tensor_hom_ext (h N), Mod.hom_ext fun m => ?_⟩) fun _ => tensor_hom_ext fun _ _ => rfl⟩
  obtain ⟨x, rfl⟩ := (N.inductionRel φ).mkQ_surjective m
  exact LinearMap.congr_fun (TensorProduct.ext'
    (g := Mod.Hom.base (AlgHom.indUncurry φ (alongUnit φ h1 N) ≫ F N) ∘ₗ N.inductionMk φ)
    (h := N.inductionMk φ) fun a n => congrArg (F N).toLinearMap (h N a n)) x

/-- Give-back. On homotopy categories it is the tensor product of induction too. -/
theorem homotopyTensor_along :
    Nonempty (homotopyTensor (along φ h1) ≅ inductionTensorHomotopy φ) :=
  (tensorFunctor_along φ h1).map fun e =>
    CategoryTheory.Quotient.natIsoLift _ (Functor.isoWhiskerRight e (toHomotopy A))

/-- The identity morphism. -/
def idHom (A : Alg k p δ) : PDG.AlgHom A A where
  toNonUnitalAlgHom := NonUnitalAlgHom.id k A.carrier
  map_mem _ _ h := h
  map_d _ := rfl

/-- Example. The algebra `A` as a bimodule over itself. -/
def regularBimodule (A : Alg k p δ) : Bimodule A A :=
  along (idHom A) rfl

/-- Value. In the bimodule `A` both actions are multiplication. -/
theorem regularBimodule_actions (a c b : A.carrier) :
    lact (regularBimodule A) a c = a * c ∧ ract (regularBimodule A) c b = c * b :=
  ⟨congrArg (a * ·) (mul_one c), one_mul (c * b)⟩

/-- Value. There is an isomorphism `A ⊗_A N ≅ N` that takes `a ⊗ n` to `a n`. -/
def regularIso (N : Mod A) : tensor (regularBimodule A) N ≅ N :=
  let t := alongTmul (idHom A) rfl N
  have h (a : A.carrier) (n : N.carrier) : t 1 (a • n) = t a n :=
    (alongTmul_mul (idHom A) rfl N 1 a n).symm.trans (congrArg (t · n) (one_mul a))
  { hom := tensorDesc (Algebra.lsmul k k N.carrier :
        A.carrier →ₐ[k] Module.End k N.carrier).toLinearMap
      (fun b (a : A.carrier) n => (congrArg (· • n) (one_mul (a * b))).trans (mul_smul a b n))
      (fun a (c : A.carrier) n => (congrArg (fun c => (a * c) • n) (mul_one c)).trans
        (mul_smul a c n))
      (fun _ _ _ ha _ hn => N.smul_mem ha hn) fun a n => (N.leibniz a n).symm
    inv :=
      { toLinearMap :=
          { toFun := t 1
            map_add' := map_add (t 1)
            map_smul' := fun a n => (h a n).trans ((congrArg (t · n) (mul_one a)).symm.trans
              (smul_alongTmul (idHom A) rfl N a 1 n).symm) }
        map_mem := fun i n hn => by
          have := tmul_mem (X := regularBimodule A) A.isPDGAlgebra.graded.one_mem hn
          rwa [zero_add] at this
        map_d := fun n => by
          have h : t (A.d 1) n = 0 := by rw [d_one, map_zero, LinearMap.zero_apply]
          exact ((congrArg (· + t 1 (N.d n)) h).trans (zero_add _)).symm }
    hom_inv_id := tensor_hom_ext h
    inv_hom_id := Mod.hom_ext fun n => one_smul A.carrier n }

/-- Value. Tensoring with `A` over `A` changes nothing. -/
theorem tensorFunctor_regularBimodule :
    Nonempty (tensorFunctor.obj (regularBimodule A) ≅ 𝟭 (Mod A)) :=
  ⟨NatIso.ofComponents regularIso fun f => tensor_hom_ext fun a n =>
    (f.toLinearMap.map_smul (show A.carrier from a) n).symm⟩

/-- Value. On homotopy categories too. -/
theorem homotopyTensor_regularBimodule :
    Nonempty (homotopyTensor (regularBimodule A) ≅ 𝟭 (HomotopyCategory A)) :=
  (tensorFunctor_regularBimodule (A := A)).map fun e =>
    CategoryTheory.Quotient.natIsoLift _ (Functor.isoWhiskerRight e (toHomotopy A))

end Along

section Homotopy

variable {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A B : Alg k p δ}
  (X : Bimodule A B)

/-- Value. On the classes of modules and morphisms the functor is `X ⊗_B -`. -/
theorem toHomotopy_comp_homotopyTensor :
    toHomotopy B ⋙ homotopyTensor X = tensorFunctor.obj X ⋙ toHomotopy A :=
  rfl

end Homotopy

end TensorSanity

end Published5.PDG

end
