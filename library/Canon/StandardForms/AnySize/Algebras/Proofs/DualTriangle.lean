import Canon.StandardForms.AnySize.Algebras.Proofs.EdgeExtensions
import Canon.StandardForms.AnySize.Algebras.Proofs.OppositeZigzag
import Canon.StandardForms.AnySize.Algebras.Proofs.SeparableEdges

/-!
# Pairings and the zigzag of framed edges of finite separable strings

A framed edge over `⟨2⟩` folds to the tensor product of its two sides, the products of algebra
elements acting factor by factor.  When two framed edges over `⟨1⟩` read as the unit of the duality
of an algebra with its opposite tensored with the algebra and as the algebra tensored with the
counit, their composite is the degenerate edge of an isomorphism.

## Main results

* `StandardForms.AnySize.Algebras.SepEdge.exists_pairing`
* `StandardForms.AnySize.Algebras.IsSegalCategories.exists_framedEdge_two`
* `StandardForms.AnySize.Algebras.SepEdge.isComposite_const_of_zigzag`
-/

universe u v

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace StandardForms.AnySize.Algebras

open CobordismGeneral.Algebras

/-- Two framed edges over `⟨1⟩` are the sides of one over `⟨2⟩`. -/
theorem IsSegalCategories.exists_framedEdge_two {G : SegalGamma ⥤ SimplexCategoryᵒᵖ ⥤ Cat.{v, v}}
    (hG : IsSegalCategories G) {g₀ g₁ : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)}
    (h₀ : g₀ = SegalGamma.segalMorphism 2 0) (h₁ : g₁ = SegalGamma.segalMorphism 2 1)
    {x y : (G.obj (2 : ℕ)).obj (op ⦋0⦌)}
    (E₀ : FramedEdge (G.obj (1 : ℕ)) (((G.map g₀).app (op ⦋0⦌)).toFunctor.obj x)
      (((G.map g₀).app (op ⦋0⦌)).toFunctor.obj y))
    (E₁ : FramedEdge (G.obj (1 : ℕ)) (((G.map g₁).app (op ⦋0⦌)).toFunctor.obj x)
      (((G.map g₁).app (op ⦋0⦌)).toFunctor.obj y)) :
    ∃ F : FramedEdge (G.obj (2 : ℕ)) x y,
      (F.map (G.map g₀)).Rel E₀ ∧ (F.map (G.map g₁)).Rel E₁ := by
  subst h₀ h₁
  obtain ⟨F, hF⟩ := hG.exists_framedEdge 2 (fun β => match β with
    | 0 => E₀
    | 1 => E₁)
  exact ⟨F, hF 0, hF 1⟩

variable {k : Type u} [Field k]

namespace SepEdge

section Pairing

variable {g₀ g₁ g : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)}
  {x y : ((separableFunctor k).obj (2 : ℕ)).obj (op ⦋0⦌)}

/-- The image of an object over `⟨2⟩` under a map of labels. -/
abbrev pairPoint (g : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ))
    (x : ((separableFunctor k).obj (2 : ℕ)).obj (op ⦋0⦌)) : SepPoint k :=
  (((separableFunctor k).map g).app (op ⦋0⦌)).toFunctor.obj x

variable (x) in
/-- The product of the algebras of an object over `⟨2⟩` along a partition. -/
abbrev pairProduct
    (h : Labels.IsPartition
      (Labels.preimage g₀.hom.toFun g₀.hom.map_point (Labels.single (0 : Fin 1)))
      (Labels.preimage g₁.hom.toFun g₁.hom.map_point (Labels.single (0 : Fin 1)))
      (Labels.preimage g.hom.toFun g.hom.map_point (Labels.single (0 : Fin 1)))) :
    (sepAlg (pairPoint g₀ x)).carrier →ₗ[k] (sepAlg (pairPoint g₁ x)).carrier →ₗ[k]
      (sepAlg (pairPoint g x)).carrier :=
  Family.mul (ObjectProperty.FullSubcategory.obj x) h (le_refl (0 : Fin 1))

variable (h : Labels.IsPartition
    (Labels.preimage g₀.hom.toFun g₀.hom.map_point (Labels.single (0 : Fin 1)))
    (Labels.preimage g₁.hom.toFun g₁.hom.map_point (Labels.single (0 : Fin 1)))
    (Labels.preimage g.hom.toFun g.hom.map_point (Labels.single (0 : Fin 1))))
  (F : FramedEdge ((separableFunctor k).obj (2 : ℕ)) x y)
  {E₀ : SepEdge (pairPoint g₀ x) (pairPoint g₀ y)}
  {E₁ : SepEdge (pairPoint g₁ x) (pairPoint g₁ y)}
  (h₀ : (F.map ((separableFunctor k).map g₀)).Rel E₀)
  (h₁ : (F.map ((separableFunctor k).map g₁)).Rel E₁)

include h₀ h₁

/-- A framed edge over `⟨2⟩` folds to the tensor product of its sides. -/
theorem exists_pairing :
    ∃ u : E₀.car →ₗ[k] E₁.car →ₗ[k] SepEdge.car (F.map ((separableFunctor k).map g)),
      Function.Bijective (TensorProduct.lift u) ∧
      (∀ a₀ a₁ m n, SepEdge.lact (F.map ((separableFunctor k).map g)) (pairProduct x h a₀ a₁)
          (u m n) = u (E₀.lact a₀ m) (E₁.lact a₁ n)) ∧
      ∀ m n b₀ b₁, SepEdge.ract (F.map ((separableFunctor k).map g)) (u m n)
          (pairProduct y h b₀ b₁) = u (E₀.ract m b₀) (E₁.ract n b₁) := by
  let F₀ : SepEdge (pairPoint g₀ x) (pairPoint g₀ y) := F.map ((separableFunctor k).map g₀)
  let F₁ : SepEdge (pairPoint g₁ x) (pairPoint g₁ y) := F.map ((separableFunctor k).map g₁)
  let Fg : SepEdge (pairPoint g x) (pairPoint g y) := F.map ((separableFunctor k).map g)
  obtain ⟨e₀, hl₀, hr₀⟩ := exists_linearEquiv_of_rel h₀.symm
  obtain ⟨e₁, hl₁, hr₁⟩ := exists_linearEquiv_of_rel h₁.symm
  let Z := ObjectProperty.FullSubcategory.obj F.obj
  let μ : F₀.car →ₗ[k] F₁.car →ₗ[k] Fg.car := Family.mul Z h (Fin.zero_le (1 : Fin 2))
  have hμ : Function.Bijective (TensorProduct.lift μ) := Z.bijective h (Fin.zero_le (1 : Fin 2))
  refine ⟨μ.compl₁₂ e₀.toLinearMap e₁.toLinearMap, ?_, fun a₀ a₁ m n => ?_,
    fun m n b₀ b₁ => ?_⟩
  · rw [show TensorProduct.lift (μ.compl₁₂ e₀.toLinearMap e₁.toLinearMap) =
        TensorProduct.lift μ ∘ₗ (TensorProduct.congr e₀ e₁).toLinearMap from
      TensorProduct.ext' fun m n => rfl]
    exact hμ.comp (TensorProduct.congr e₀ e₁).bijective
  · obtain ⟨u₀, rfl⟩ := F₀.leftEquiv.surjective a₀
    obtain ⟨u₁, rfl⟩ := F₁.leftEquiv.surjective a₁
    have key : pairProduct x h (F₀.leftEquiv u₀) (F₁.leftEquiv u₁) =
        Fg.leftEquiv (Family.mul Z h (le_refl (0 : Fin 2)) u₀ u₁) :=
      ((InducedCategory.Hom.hom F.left.hom).map_mul h (le_refl (0 : Fin 1))
        u₀ u₁).symm
    refine (congrArg (fun t => Fg.lact t (μ (e₀ m) (e₁ n))) key).trans
      ((lact_leftEquiv Fg _ _).trans ?_)
    refine (Z.interchange h (le_refl (0 : Fin 2)) (Fin.zero_le (1 : Fin 2)) u₀ u₁ _ _).trans ?_
    exact congrArg₂ (fun p q => μ p q) ((lact_leftEquiv F₀ u₀ _).symm.trans (hl₀ _ m).symm)
      ((lact_leftEquiv F₁ u₁ _).symm.trans (hl₁ _ n).symm)
  · obtain ⟨u₀, rfl⟩ := F₀.rightEquiv.surjective b₀
    obtain ⟨u₁, rfl⟩ := F₁.rightEquiv.surjective b₁
    have key : pairProduct y h (F₀.rightEquiv u₀) (F₁.rightEquiv u₁) =
        Fg.rightEquiv (Family.mul Z h (le_refl (1 : Fin 2)) u₀ u₁) :=
      ((InducedCategory.Hom.hom F.right.hom).map_mul h (le_refl (0 : Fin 1))
        u₀ u₁).symm
    refine (congrArg (fun t => Fg.ract (μ (e₀ m) (e₁ n)) t) key).trans
      ((ract_rightEquiv Fg _ _).trans ?_)
    refine (Z.interchange h (Fin.zero_le (1 : Fin 2)) (le_refl (1 : Fin 2)) _ _ u₀ u₁).trans ?_
    exact congrArg₂ (fun p q => μ p q) ((ract_rightEquiv F₀ _ u₀).symm.trans (hr₀ m _).symm)
      ((ract_rightEquiv F₁ _ u₁).symm.trans (hr₁ n _).symm)

end Pairing

/-- The zigzag isomorphism for carriers, with its two outer actions. -/
theorem exists_zigzag_equiv_carriers {R M : Type u} [Ring R] [Algebra k R] [AddCommGroup M]
    [Module k M] {L N Z : ModuleCat.{u} k}
    {r : L →ₗ[k] M →ₗ[k] L} {l : M →ₗ[k] N →ₗ[k] N} {c : L →ₗ[k] N →ₗ[k] Z}
    (h : IsBalanced (k := k) (M := L) (A := M) (N := N) (L := Z) r l c)
    (u : R →ₗ[k] R →ₗ[k] L) (hu : Function.Bijective (TensorProduct.lift u))
    (v : R →ₗ[k] R →ₗ[k] N) (hv : Function.Bijective (TensorProduct.lift v))
    (w : R →ₗ[k] R →ₗ[k] R →ₗ[k] M)
    (hw : Submodule.span k (Set.range fun p : R × R × R => w p.1 p.2.1 p.2.2) = ⊤)
    (hr : ∀ x a p q t, r (u x a) (w p q t) = u (q * x * p) (a * t))
    (hl : ∀ p q t s y, l (w p q t) (v s y) = v (p * s) (t * y * q))
    (lL : R →ₗ[k] L →ₗ[k] L) (lZ : R →ₗ[k] Z →ₗ[k] Z)
    (hleft : ∀ b x a, lL b (u x a) = u x (b * a))
    (hcl : ∀ b m n, lZ b (c m n) = c (lL b m) n)
    (rN : N →ₗ[k] R →ₗ[k] N) (rZ : Z →ₗ[k] R →ₗ[k] Z)
    (hright : ∀ s y b, rN (v s y) b = v (s * b) y)
    (hcr : ∀ m n b, rZ (c m n) b = c m (rN n b)) :
    ∃ e : R ≃ₗ[k] Z, (∀ b z, lZ b (e z) = e (b * z)) ∧ ∀ z b, rZ (e z) b = e (z * b) := by
  obtain ⟨e, he⟩ :=
    exists_zigzag_equiv (k := k) (A := R) (L := L) (M := M) (N := N) (Z := Z) u v w h hu hv hw hr hl
  have he' : ∀ z, e z = c (u 1 z) (v 1 1) := fun z =>
    (congrArg e (by simp)).trans (he 1 z 1 1)
  refine ⟨e, fun b z => ?_, fun z b => ?_⟩
  · rw [he', hcl, hleft, he']
  · rw [he', hcr, hright]
    exact (he 1 z (1 * b) 1).symm.trans (congrArg e (by simp))

/-- Composition in a chain of two steps, over a copy of the middle algebra. -/
theorem isBalanced_sides {a b c : SepPoint k}
    (T : ((separableFunctor k).obj (1 : ℕ)).obj (op ⦋2⦌))
    (t₀ : (vertexPull ((separableFunctor k).obj (1 : ℕ)) 2 0).obj T ≅ a)
    (t₁ : (vertexPull ((separableFunctor k).obj (1 : ℕ)) 2 1).obj T ≅ b)
    (t₂ : (vertexPull ((separableFunctor k).obj (1 : ℕ)) 2 2).obj T ≅ c) :
    IsBalanced (k := k) (M := SepEdge.car (FramedEdge.side₀₁ T t₀ t₁)) (A := (sepAlg b).carrier)
      (N := SepEdge.car (FramedEdge.side₁₂ T t₁ t₂)) (L := SepEdge.car (FramedEdge.side₀₂ T t₀ t₂))
      (SepEdge.ract (FramedEdge.side₀₁ T t₀ t₁)) (SepEdge.lact (FramedEdge.side₁₂ T t₁ t₂))
      (show SepEdge.car (FramedEdge.side₀₁ T t₀ t₁) →ₗ[k] SepEdge.car (FramedEdge.side₁₂ T t₁ t₂)
          →ₗ[k] SepEdge.car (FramedEdge.side₀₂ T t₀ t₂) from
        ((sepEval k 2).obj T).comp (show (0 : Fin 3) ≤ 1 by decide)
          (show (1 : Fin 3) ≤ 2 by decide)) :=
  (((sepEval k 2).obj T).balanced (show (0 : Fin 3) ≤ 1 by decide)
      (show (1 : Fin 3) ≤ 2 by decide)).congr
    (LinearEquiv.refl k _) (SepEdge.rightEquiv (FramedEdge.side₀₁ T t₀ t₁)).toLinearEquiv
    (LinearEquiv.refl k _) (LinearEquiv.refl k _)
    (fun m z => ract_rightEquiv (FramedEdge.side₀₁ T t₀ t₁) m z)
    (fun z n => lact_leftEquiv (FramedEdge.side₁₂ T t₁ t₂) z n)
    fun _ _ => rfl

/-- **The zigzag composite is the edge of an isomorphism.** -/
theorem isComposite_const_of_zigzag (hG : IsSegalCategories (separableFunctor k))
    (hS : LiftsVertices ((separableFunctor k).obj (1 : ℕ)) 1)
    (hS₂ : LiftsVertices ((separableFunctor k).obj (1 : ℕ)) 2)
    {a b c : SepPoint k} {E₁ : SepEdge a b} {E₂ : SepEdge b c} {R : Type u} [Ring R] [Algebra k R]
    (aa : R ≃ₐ[k] (sepAlg a).carrier) (ac : R ≃ₐ[k] (sepAlg c).carrier) (ψ : a ≅ c)
    (hψ : ∀ r, sepAlgEquiv ψ (aa r) = ac r)
    (u : R →ₗ[k] R →ₗ[k] E₁.car) (hu : Function.Bijective (TensorProduct.lift u))
    (v : R →ₗ[k] R →ₗ[k] E₂.car) (hv : Function.Bijective (TensorProduct.lift v))
    (w : R →ₗ[k] R →ₗ[k] R →ₗ[k] (sepAlg b).carrier)
    (hw : Submodule.span k (Set.range fun p : R × R × R => w p.1 p.2.1 p.2.2) = ⊤)
    (hr : ∀ x z p q t, E₁.ract (u x z) (w p q t) = u (q * x * p) (z * t))
    (hl : ∀ p q t s y, E₂.lact (w p q t) (v s y) = v (p * s) (t * y * q))
    (hL : ∀ r x z, E₁.lact (aa r) (u x z) = u x (r * z))
    (hN : ∀ s y r, E₂.ract (v s y) (ac r) = v (s * r) y) :
    HoArrow.IsComposite (E₁.arrow hS) (E₂.arrow hS) ((FramedEdge.const ψ).arrow hS) := by
  obtain ⟨T, t₀, t₁, t₂, h₀₁, h₁₂⟩ := hG.exists_framedTriangle E₁ E₂
  let S₁ : SepEdge a b := FramedEdge.side₀₁ T t₀ t₁
  let S₂ : SepEdge b c := FramedEdge.side₁₂ T t₁ t₂
  let S₃ : SepEdge a c := FramedEdge.side₀₂ T t₀ t₂
  obtain ⟨f, hf₀, hf₁⟩ := exists_linearEquiv_of_rel h₀₁.symm
  obtain ⟨g, hg₀, hg₁⟩ := exists_linearEquiv_of_rel h₁₂.symm
  let C := (sepEval k 2).obj T
  let cT : S₁.car →ₗ[k] S₂.car →ₗ[k] S₃.car :=
    C.comp (show (0 : Fin 3) ≤ 1 by decide) (show (1 : Fin 3) ≤ 2 by decide)
  have hu' : Function.Bijective (TensorProduct.lift (u.compr₂ f.toLinearMap)) := by
    rw [show TensorProduct.lift (u.compr₂ f.toLinearMap) =
      f.toLinearMap ∘ₗ TensorProduct.lift u from TensorProduct.ext' fun _ _ => rfl]
    exact f.bijective.comp hu
  have hv' : Function.Bijective (TensorProduct.lift (v.compr₂ g.toLinearMap)) := by
    rw [show TensorProduct.lift (v.compr₂ g.toLinearMap) =
      g.toLinearMap ∘ₗ TensorProduct.lift v from TensorProduct.ext' fun _ _ => rfl]
    exact g.bijective.comp hv
  have hcl : ∀ (r : R) m n, S₃.lact (aa r) (cT m n) = cT (S₁.lact (aa r) m) n := fun r m n => by
    obtain ⟨z, hz⟩ := S₃.leftEquiv.surjective (aa r)
    rw [← hz]
    refine (lact_leftEquiv S₃ z _).trans ?_
    refine (C.assoc le_rfl (show (0 : Fin 3) ≤ 1 by decide) (show (1 : Fin 3) ≤ 2 by decide)
      z m n).symm.trans ?_
    exact congrArg (fun t => cT t n) (lact_leftEquiv S₁ z m).symm
  have hcr : ∀ m n (r : R), S₃.ract (cT m n) (ac r) = cT m (S₂.ract n (ac r)) := fun m n r => by
    obtain ⟨z, hz⟩ := S₃.rightEquiv.surjective (ac r)
    rw [← hz]
    refine (ract_rightEquiv S₃ _ z).trans ?_
    refine (C.assoc (show (0 : Fin 3) ≤ 1 by decide) (show (1 : Fin 3) ≤ 2 by decide) le_rfl
      m n z).trans ?_
    exact congrArg (cT m) (ract_rightEquiv S₂ n z).symm
  obtain ⟨e, hl', hr'⟩ := exists_zigzag_equiv_carriers
    (L := S₁.car) (N := S₂.car) (Z := S₃.car) (c := cT) (isBalanced_sides T t₀ t₁ t₂)
    (u.compr₂ f.toLinearMap) hu' (v.compr₂ g.toLinearMap) hv' w hw
    (fun x z p q t => (hf₁ _ _).symm.trans (congrArg f (hr x z p q t)))
    (fun p q t s y => (hg₀ _ _).symm.trans (congrArg g (hl p q t s y)))
    (S₁.lact ∘ₗ aa.toLinearEquiv.toLinearMap) (S₃.lact ∘ₗ aa.toLinearEquiv.toLinearMap)
    (fun r x z => (hf₀ _ _).symm.trans (congrArg f (hL r x z))) hcl
    (S₂.ract.compl₂ ac.toLinearEquiv.toLinearMap) (S₃.ract.compl₂ ac.toLinearEquiv.toLinearMap)
    (fun s y r => (hg₁ _ _).symm.trans (congrArg g (hN s y r))) hcr
  obtain ⟨ec, hcl', hcr'⟩ := exists_linearEquiv_const ψ
  let E : SepEdge.car (FramedEdge.const ψ) ≃ₗ[k] S₃.car :=
    ec.symm.trans (aa.toLinearEquiv.symm.trans e)
  have hE : ∀ z, E (ec (aa z)) = e z := fun z => by simp [E]
  have hrel : (FramedEdge.const ψ).Rel S₃ := by
    refine rel_of_linearEquiv E (fun x m => ?_) fun m y => ?_
    · obtain ⟨r, rfl⟩ := aa.surjective x
      obtain ⟨m', rfl⟩ := ec.surjective m
      obtain ⟨z, rfl⟩ := aa.surjective m'
      rw [hcl', ← map_mul, hE, hE]
      exact (hl' r z).symm
    · obtain ⟨r, rfl⟩ := ac.surjective y
      obtain ⟨m', rfl⟩ := ec.surjective m
      obtain ⟨z, rfl⟩ := aa.surjective m'
      rw [hcr', ← hψ r, AlgEquiv.symm_apply_apply, hψ r, ← map_mul, hE, hE]
      exact (hr' z r).symm
  have h := FramedEdge.isComposite_sides hS hS₂ T t₀ t₁ t₂
  rw [FramedEdge.arrow_eq_of_rel hS h₀₁, FramedEdge.arrow_eq_of_rel hS h₁₂,
    FramedEdge.arrow_eq_of_rel hS hrel.symm] at h
  exact h

end SepEdge

end StandardForms.AnySize.Algebras
