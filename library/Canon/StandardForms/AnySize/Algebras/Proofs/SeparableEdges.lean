import Canon.StandardForms.AnySize.Algebras.Proofs.ChainOfBimodule
import Canon.StandardForms.AnySize.Algebras.Proofs.EdgeCategory
import Canon.CobordismGeneral.Algebras.Proofs.FramedEdges
import Canon.StandardForms.AnySize.Algebras.Proofs.Objects
import Canon.StandardForms.AnySize.Algebras.Proofs.SeparableStrings

/-!
# Framed edges of finite separable strings as bimodules

A framed edge over `⟨1⟩` in the subobject of finite separable strings is a bimodule over the
algebras of its two ends, and an isomorphism of these bimodules relates two framed edges.  Every
finite-dimensional bimodule between two such algebras occurs.

## Main definitions and results

* `StandardForms.AnySize.Algebras.separableFunctor k`: the subobject.
* `StandardForms.AnySize.Algebras.SepEdge.lact`, `ract`: the two actions.
* `StandardForms.AnySize.Algebras.SepEdge.rel_of_linearEquiv`
* `StandardForms.AnySize.Algebras.SepEdge.exists_of_bimodule`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat MulOpposite Morita

noncomputable section

namespace StandardForms.AnySize.Algebras

open CobordismGeneral.Algebras

variable (k : Type u) [Field k]

/-- The full subobject of the families on the finite separable strings. -/
abbrev separableFunctor : SegalGamma ⥤ SimplexCategoryᵒᵖ ⥤ Cat.{u + 1, u + 1} :=
  fullSub (familyFunctor k) (finiteSeparableString k)

/-- The chain of a finite separable string over `⟨1⟩`, as a functor. -/
def sepEval (p : ℕ) : ((separableFunctor k).obj (1 : ℕ)).obj (op ⦋p⦌) ⥤ Chain k p :=
  (subProp (familyFunctor k) (finiteSeparableString k) (1 : ℕ) (op ⦋p⦌)).ι ⋙
    Family.evalAt k (Labels.single (0 : Fin 1))

variable {k}

/-- Reading the chain is fully faithful. -/
def sepEvalFullyFaithful (p : ℕ) : (sepEval k p).FullyFaithful :=
  (ObjectProperty.fullyFaithfulι _).comp
    (Functor.FullyFaithful.ofFullyFaithful (Family.evalAt k (Labels.single (0 : Fin 1))))

/-- An object over `⟨1⟩` with no steps. -/
abbrev SepPoint (k : Type u) [Field k] : Type (u + 1) :=
  ((separableFunctor k).obj (1 : ℕ)).obj (op ⦋0⦌)

/-- The algebra of an object over `⟨1⟩` with no steps. -/
abbrev sepAlg (a : SepPoint k) : Alg2.{u} k :=
  ((sepEval k 0).obj a).vertexAlg 0

/-- An isomorphism of objects is an isomorphism of their algebras. -/
def sepAlgEquiv {a b : SepPoint k} (e : a ≅ b) : (sepAlg a).carrier ≃ₐ[k] (sepAlg b).carrier :=
  Chain.Hom.vertexEquiv ((sepEval k 0).map e.hom) 0

/-- The isomorphism of algebras of an inverse. -/
theorem sepAlgEquiv_symm_apply {a b : SepPoint k} (e : a ≅ b) (x : (sepAlg b).carrier) :
    (sepAlgEquiv e).symm x = sepAlgEquiv e.symm x := by
  refine (sepAlgEquiv e).symm_apply_eq.2 (Eq.symm ?_)
  exact congrArg (fun f => Chain.Hom.app f (le_refl (0 : Fin (0 + 1))) x)
    (((sepEval k 0).map_comp e.inv e.hom).symm.trans
      ((congrArg (sepEval k 0).map e.inv_hom_id).trans ((sepEval k 0).map_id b)))

/-- An element of the algebra of an object, together with the space in which it lies. -/
def sepVec {a : SepPoint k} (x : (sepAlg a).carrier) : Σ V : ModuleCat.{u} k, V :=
  ⟨((sepEval k 0).obj a).car 0 0 le_rfl, x⟩

/-- Elements of one algebra with the same underlying vector are equal. -/
theorem sepVec_injective {a : SepPoint k} : Function.Injective (sepVec (a := a)) :=
  fun _ _ h => vec_injective h

/-- The isomorphism of algebras of an identification keeps the underlying vectors. -/
theorem sepVec_eqToIso {a b : SepPoint k} (h : a = b) (x : (sepAlg a).carrier) :
    sepVec (sepAlgEquiv (eqToIso h) x) = sepVec x := by
  subst h
  rfl

/-- The isomorphism of algebras of a composite. -/
theorem sepAlgEquiv_trans_apply {a b c : SepPoint k} (e : a ≅ b) (e' : b ≅ c)
    (x : (sepAlg a).carrier) : sepAlgEquiv (e ≪≫ e') x = sepAlgEquiv e' (sepAlgEquiv e x) :=
  congrArg (fun f => Chain.Hom.app f (le_refl (0 : Fin (0 + 1))) x)
    ((sepEval k 0).map_comp e.hom e'.hom)

/-- The isomorphism of objects of an isomorphism of their algebras. -/
def sepIso {a b : SepPoint k} (e : (sepAlg a).carrier ≃ₐ[k] (sepAlg b).carrier) : a ≅ b :=
  (sepEvalFullyFaithful 0).preimageIso (pointIso e)

/-- The isomorphism of algebras of the object isomorphism of one is that one. -/
theorem sepAlgEquiv_sepIso {a b : SepPoint k} (e : (sepAlg a).carrier ≃ₐ[k] (sepAlg b).carrier)
    (x : (sepAlg a).carrier) : sepAlgEquiv (sepIso e) x = e x :=
  congrArg (fun g => Chain.Hom.app g (le_refl (0 : Fin (0 + 1))) x)
    ((sepEvalFullyFaithful (k := k) 0).map_preimage (pointHom e))

/-- The algebras of the objects are finite-dimensional and separable. -/
theorem finite_separable_sepAlg (a : SepPoint k) :
    Module.Finite k (((sepEval k 0).obj a).car 0 0 le_rfl) ∧
      Frobenius.IsSeparableAlgebra k (sepAlg a).carrier :=
  have h := (subProp_finiteSeparableString_iff (m := 1) (p := 0)
    (ObjectProperty.FullSubcategory.obj a)).1 a.property (Labels.single (0 : Fin 1))
  ⟨h.1 le_rfl, h.2 0⟩

/-- A framed edge between two objects over `⟨1⟩`. -/
abbrev SepEdge (a b : SepPoint k) : Type (u + 1) :=
  FramedEdge ((separableFunctor k).obj (1 : ℕ)) a b

namespace SepEdge

variable {a b a' b' : SepPoint k}

/-- The chain of a framed edge. -/
abbrev chain (E : SepEdge a b) : Chain k 1 := (sepEval k 1).obj E.obj

/-- The carrier of the bimodule of a framed edge. -/
abbrev car (E : SepEdge a b) : ModuleCat.{u} k :=
  E.chain.car 0 1 (Fin.zero_le 1)

/-- The first end of the chain of a framed edge. -/
def leftEquiv (E : SepEdge a b) : (E.chain.vertexAlg 0).carrier ≃ₐ[k] (sepAlg a).carrier :=
  sepAlgEquiv E.left

/-- The last end of the chain of a framed edge. -/
def rightEquiv (E : SepEdge a b) : (E.chain.vertexAlg 1).carrier ≃ₐ[k] (sepAlg b).carrier :=
  sepAlgEquiv E.right

/-- The chain of a framed edge with its ends marked by the algebras of the frame. -/
def marked (E : SepEdge a b) : MarkedEdge (sepAlg a) (sepAlg b) :=
  ⟨E.chain, E.leftEquiv.symm, E.rightEquiv.symm⟩

/-- The left action of a framed edge. -/
def lact (E : SepEdge a b) : (sepAlg a).carrier →ₗ[k] E.car →ₗ[k] E.car :=
  (E.chain.comp le_rfl (Fin.zero_le 1)).comp E.leftEquiv.symm.toLinearEquiv.toLinearMap

/-- The right action of a framed edge. -/
def ract (E : SepEdge a b) : E.car →ₗ[k] (sepAlg b).carrier →ₗ[k] E.car :=
  (E.chain.comp (Fin.zero_le 1) le_rfl).compl₂ E.rightEquiv.symm.toLinearEquiv.toLinearMap

/-- The left action is composition in the chain. -/
theorem lact_leftEquiv (E : SepEdge a b) (x : (E.chain.vertexAlg 0).carrier) (m : E.car) :
    E.lact (E.leftEquiv x) m = E.chain.comp le_rfl (Fin.zero_le 1) x m :=
  congrArg (fun t => E.chain.comp le_rfl (Fin.zero_le 1) t m) (E.leftEquiv.symm_apply_apply x)

/-- The right action is composition in the chain. -/
theorem ract_rightEquiv (E : SepEdge a b) (m : E.car) (y : (E.chain.vertexAlg 1).carrier) :
    E.ract m (E.rightEquiv y) = E.chain.comp (Fin.zero_le 1) le_rfl m y :=
  congrArg (E.chain.comp (Fin.zero_le 1) le_rfl m) (E.rightEquiv.symm_apply_apply y)

/-- The unit acts trivially on the left. -/
theorem lact_one (E : SepEdge a b) (m : E.car) : E.lact 1 m = m :=
  (congrArg (fun t => E.chain.comp le_rfl (Fin.zero_le 1) t m) (map_one E.leftEquiv.symm)).trans
    (E.chain.one_comp _ m)

/-- The unit acts trivially on the right. -/
theorem ract_one (E : SepEdge a b) (m : E.car) : E.ract m 1 = m :=
  (congrArg (E.chain.comp (Fin.zero_le 1) le_rfl m) (map_one E.rightEquiv.symm)).trans
    (E.chain.comp_one _ m)

/-- The left action through a changed frame. -/
theorem lact_reframe (E : SepEdge a b) (α : a ≅ a') (β : b ≅ b') (x : (sepAlg a).carrier)
    (m : E.car) : SepEdge.lact (E.reframe α β) (sepAlgEquiv α x) m = E.lact x m := by
  obtain ⟨y, rfl⟩ := E.leftEquiv.surjective x
  rw [lact_leftEquiv]
  refine Eq.trans ?_ (lact_leftEquiv (E.reframe α β) y m)
  exact congrArg (fun t => SepEdge.lact (E.reframe α β) t m) (sepAlgEquiv_trans_apply _ _ _).symm

/-- The right action through a changed frame. -/
theorem ract_reframe (E : SepEdge a b) (α : a ≅ a') (β : b ≅ b') (y : (sepAlg b).carrier)
    (m : E.car) : SepEdge.ract (E.reframe α β) m (sepAlgEquiv β y) = E.ract m y := by
  obtain ⟨z, rfl⟩ := E.rightEquiv.surjective y
  rw [ract_rightEquiv]
  refine Eq.trans ?_ (ract_rightEquiv (E.reframe α β) m z)
  exact congrArg (SepEdge.ract (E.reframe α β) m) (sepAlgEquiv_trans_apply _ _ _).symm

/-- Related framed edges have isomorphic bimodules. -/
theorem exists_linearEquiv_of_rel {E E' : SepEdge a b} (h : E.Rel E') :
    ∃ e : E.car ≃ₗ[k] E'.car, (∀ x m, e (E.lact x m) = E'.lact x (e m)) ∧
      ∀ m y, e (E.ract m y) = E'.ract (e m) y := by
  obtain ⟨θ, h₀, h₁⟩ := h
  let f := (sepEval k 1).mapIso θ
  refine ⟨Chain.isoApp f (Fin.zero_le 1), fun x m => ?_, fun m y => ?_⟩
  · obtain ⟨u, rfl⟩ := E.leftEquiv.surjective x
    rw [lact_leftEquiv, Chain.isoApp_apply, Chain.isoApp_apply]
    refine (f.hom.map_comp le_rfl (Fin.zero_le 1) u m).trans ?_
    refine (lact_leftEquiv E' _ _).symm.trans (congrArg (fun t => E'.lact t _) ?_)
    exact congrArg (fun g : (sepEval k 0).obj ((vertexPull _ 1 0).obj E.obj) ⟶
        (sepEval k 0).obj a => Chain.Hom.app g (le_refl (0 : Fin (0 + 1))) u)
      (((sepEval k 0).map_comp _ _).symm.trans (congrArg (sepEval k 0).map h₀))
  · obtain ⟨u, rfl⟩ := E.rightEquiv.surjective y
    rw [ract_rightEquiv, Chain.isoApp_apply, Chain.isoApp_apply]
    refine (f.hom.map_comp (Fin.zero_le 1) le_rfl m u).trans ?_
    refine (ract_rightEquiv E' _ _).symm.trans (congrArg (E'.ract _) ?_)
    exact congrArg (fun g : (sepEval k 0).obj ((vertexPull _ 1 1).obj E.obj) ⟶
        (sepEval k 0).obj b => Chain.Hom.app g (le_refl (0 : Fin (0 + 1))) u)
      (((sepEval k 0).map_comp _ _).symm.trans (congrArg (sepEval k 0).map h₁))

/-- An isomorphism of bimodules relates framed edges. -/
theorem rel_of_linearEquiv {E E' : SepEdge a b} (e : E.car ≃ₗ[k] E'.car)
    (hl : ∀ x m, e (E.lact x m) = E'.lact x (e m))
    (hr : ∀ m y, e (E.ract m y) = E'.ract (e m) y) : E.Rel E' := by
  have he : Bimodule.IsHom E.marked.bimodule.str E'.marked.bimodule.str e.toLinearMap :=
    ⟨fun x m => hl x m, fun y m => hr m y.unop⟩
  let φ : E.marked ≅ E'.marked :=
    (MarkedEdge.bimoduleFunctor _ _).preimageIso (BimoduleCat.isoMk e he)
  let f : E.chain ≅ E'.chain := ⟨φ.hom.1, φ.inv.1, congrArg Subtype.val φ.hom_inv_id,
    congrArg Subtype.val φ.inv_hom_id⟩
  let θ : E.obj ≅ E'.obj := (sepEvalFullyFaithful 1).preimageIso f
  have hθ : (sepEval k 1).map θ.hom = f.hom := (sepEvalFullyFaithful 1).map_preimage _
  refine ⟨θ, (sepEvalFullyFaithful 0).map_injective (point_hom_ext fun x => ?_),
    (sepEvalFullyFaithful 0).map_injective (point_hom_ext fun x => ?_)⟩
  · rw [Functor.map_comp]
    refine (congrArg E'.leftEquiv
      ((congrArg (fun g => Chain.Hom.app g (le_refl (0 : Fin (1 + 1))) x) hθ).trans ?_)).trans
        (E'.leftEquiv.apply_symm_apply (E.leftEquiv x))
    refine Eq.trans ?_ (φ.hom.2.1 (E.leftEquiv x))
    exact congrArg (Chain.Hom.app f.hom le_rfl) (E.leftEquiv.symm_apply_apply x).symm
  · rw [Functor.map_comp]
    refine (congrArg E'.rightEquiv
      ((congrArg (fun g => Chain.Hom.app g (le_refl (1 : Fin (1 + 1))) x) hθ).trans ?_)).trans
        (E'.rightEquiv.apply_symm_apply (E.rightEquiv x))
    refine Eq.trans ?_ (φ.hom.2.2 (E.rightEquiv x))
    exact congrArg (Chain.Hom.app f.hom le_rfl) (E.rightEquiv.symm_apply_apply x).symm

/-- The last end through a composite frame. -/
theorem rightEquiv_eq_of_eq (E : SepEdge a b) {c : SepPoint k}
    (r : (vertexPull _ 1 1).obj E.obj ≅ c) (φ : c ≅ b) (h : E.right = r ≪≫ φ)
    (u : (E.chain.vertexAlg 1).carrier) : E.rightEquiv u = sepAlgEquiv φ (sepAlgEquiv r u) :=
  (congrArg (fun t => sepAlgEquiv t u) h).trans (sepAlgEquiv_trans_apply r φ u)

/-- The carrier of a degenerate edge is the algebra. -/
theorem exists_linearEquiv_const (φ : a ≅ b) :
    ∃ e : (sepAlg a).carrier ≃ₗ[k] SepEdge.car (FramedEdge.const φ),
      (∀ x m, SepEdge.lact (FramedEdge.const φ) x (e m) = e (x * m)) ∧
        ∀ m y, SepEdge.ract (FramedEdge.const φ) (e m) y = e (m * (sepAlgEquiv φ).symm y) := by
  let E : SepEdge a b := FramedEdge.const φ
  let e : (sepAlg a).carrier ≃ₗ[k] E.car :=
    { toFun := fun m => m
      invFun := fun m => m
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨e, fun x m => ?_, fun m y => ?_⟩
  · obtain ⟨u, rfl⟩ := E.leftEquiv.surjective x
    refine (lact_leftEquiv E u (e m)).trans ?_
    exact congrArg (fun t : (sepAlg a).carrier => e (t * m))
      (sepVec_injective (sepVec_eqToIso (a := (vertexPull _ 1 0).obj E.obj) _ u).symm)
  · obtain ⟨u, rfl⟩ := E.rightEquiv.surjective y
    have h : (sepAlgEquiv φ).symm (E.rightEquiv u) =
        sepAlgEquiv (eqToIso (Functor.congr_obj
          (degeneratePull_vertexPull ((separableFunctor k).obj (1 : ℕ)) 1) a)) u :=
      (sepAlgEquiv φ).symm_apply_eq.2 (rightEquiv_eq_of_eq E _ φ rfl u)
    rw [h, ract_rightEquiv]
    exact congrArg (fun t : (sepAlg a).carrier => e (m * t)) (sepVec_injective
      (sepVec_eqToIso (Functor.congr_obj
        (degeneratePull_vertexPull ((separableFunctor k).obj (1 : ℕ)) 1) a) u).symm)

/-- Every finite-dimensional bimodule between the algebras of two objects is that of a framed
edge. -/
theorem exists_of_bimodule (a b : SepPoint k) {M : Type u} [AddCommGroup M] [Module k M]
    [Module.Finite k M] (s : Bimodule k (sepAlg a).carrier (sepAlg b).carrier M) :
    ∃ (E : SepEdge a b) (e : E.car ≃ₗ[k] M), (∀ x m, e (E.lact x m) = s.lsmul x (e m)) ∧
      ∀ m y, e (E.ract m y) = s.rsmul (op y) (e m) := by
  obtain ⟨C, hC₀, hC₁, eM, hl, hr⟩ := exists_edgeChain_over ((sepEval k 0).obj a)
    ((sepEval k 0).obj b) (BimoduleCat.of s)
  have hC : C.IsFiniteSeparable := by
    have hfin : ∀ i : Fin 2, Module.Finite k (C.car i i le_rfl) ∧
        Frobenius.IsSeparableAlgebra k (C.vertexAlg i).carrier := fun i => by
      match i with
      | 0 =>
        have := (subProp_finiteSeparableString_iff (m := 1) (p := 0)
          (ObjectProperty.FullSubcategory.obj a)).1 a.property (Labels.single (0 : Fin 1))
        rw [show Family.chain (ObjectProperty.FullSubcategory.obj a) (Labels.single (0 : Fin 1)) =
          (Chain.restrict (vertexMap 0)).obj C from hC₀.symm] at this
        exact ⟨this.1 (i := 0) le_rfl, this.2 0⟩
      | 1 =>
        have := (subProp_finiteSeparableString_iff (m := 1) (p := 0)
          (ObjectProperty.FullSubcategory.obj b)).1 b.property (Labels.single (0 : Fin 1))
        rw [show Family.chain (ObjectProperty.FullSubcategory.obj b) (Labels.single (0 : Fin 1)) =
          (Chain.restrict (vertexMap 1)).obj C from hC₁.symm] at this
        exact ⟨this.1 (i := 0) le_rfl, this.2 0⟩
    refine ⟨fun {i j} hij => ?_, fun i => (hfin i).2⟩
    match i, j, hij with
    | 0, 0, _ => exact (hfin 0).1
    | 0, 1, _ => exact Module.Finite.equiv eM.symm
    | 1, 1, _ => exact (hfin 1).1
    | 1, 0, hij => exact absurd hij (by decide)
  let F : Family k 1 1 := familyOfChains fun _ => C
  let ι : F.chain (Labels.single (0 : Fin 1)) ≅ C := familyOfChainsSingle (fun _ => C) 0
  have hF : subProp (familyFunctor k) (finiteSeparableString k) (1 : ℕ) (op ⦋1⦌) F :=
    (subProp_finiteSeparableString_iff F).2 (Family.isFiniteSeparable_of_singles F fun β =>
      hC.of_iso (familyOfChainsSingle (fun _ => C) β).symm)
  let E : SepEdge a b :=
    ⟨⟨F, hF⟩, (sepEvalFullyFaithful 0).preimageIso
        ((Chain.restrict (vertexMap (0 : Fin 2))).mapIso ι ≪≫ eqToIso hC₀),
      (sepEvalFullyFaithful 0).preimageIso
        ((Chain.restrict (vertexMap (1 : Fin 2))).mapIso ι ≪≫ eqToIso hC₁)⟩
  refine ⟨E, (Chain.isoApp ι (Fin.zero_le 1)).trans eM, fun x m => ?_, fun m y => ?_⟩
  · obtain ⟨u, rfl⟩ := E.leftEquiv.surjective x
    rw [lact_leftEquiv]
    refine (congrArg eM (ι.hom.map_comp le_rfl (Fin.zero_le 1) u m)).trans (hl _ _ _ ?_)
    have h : (sepEval k 0).map E.left.hom =
        ((Chain.restrict (vertexMap (0 : Fin 2))).mapIso ι ≪≫ eqToIso hC₀).hom :=
      (sepEvalFullyFaithful 0).map_preimage _
    refine Eq.trans ?_ (congrArg
      (fun g : (Chain.restrict (vertexMap (0 : Fin 2))).obj E.chain ⟶ (sepEval k 0).obj a =>
        vec ((Chain.Hom.app g (le_refl (0 : Fin (0 + 1))) u :
          ((sepEval k 0).obj a).car 0 0 le_rfl))) h.symm)
    exact (Chain.eqToHom_app_coe hC₀ (le_refl (0 : Fin (0 + 1))) _).symm
  · obtain ⟨u, rfl⟩ := E.rightEquiv.surjective y
    rw [ract_rightEquiv]
    refine (congrArg eM (ι.hom.map_comp (Fin.zero_le 1) le_rfl m u)).trans (hr _ _ _ ?_)
    have h : (sepEval k 0).map E.right.hom =
        ((Chain.restrict (vertexMap (1 : Fin 2))).mapIso ι ≪≫ eqToIso hC₁).hom :=
      (sepEvalFullyFaithful 0).map_preimage _
    refine Eq.trans ?_ (congrArg
      (fun g : (Chain.restrict (vertexMap (1 : Fin 2))).obj E.chain ⟶ (sepEval k 0).obj b =>
        vec ((Chain.Hom.app g (le_refl (0 : Fin (0 + 1))) u :
          ((sepEval k 0).obj b).car 0 0 le_rfl))) h.symm)
    exact (Chain.eqToHom_app_coe hC₁ (le_refl (0 : Fin (0 + 1))) _).symm

end SepEdge

end StandardForms.AnySize.Algebras
