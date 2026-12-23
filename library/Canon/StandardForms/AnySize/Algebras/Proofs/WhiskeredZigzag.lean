import Canon.StandardForms.AnySize.Algebras.Proofs.DualEdges

/-!
# The composite of a unit and a counit, each whiskered by the algebra

Two framed edges over `⟨2⟩`, one with a unit and a degenerate edge as sides, the other with a
counit and a degenerate edge, fold to two edges over `⟨1⟩`.  When the algebras at the middle agree
by reassociation, their composite is the degenerate edge of an isomorphism.

## Main results

* `StandardForms.AnySize.Algebras.SepEdge.isComposite_whiskered`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace StandardForms.AnySize.Algebras

open CobordismGeneral.Algebras

variable {k : Type u} [Field k]

/-- Three fold products of surjective pairings span. -/
theorem span_range_triple {R S T U : Type u} [AddCommGroup R] [Module k R] [AddCommGroup S]
    [Module k S] [AddCommGroup T] [Module k T] [AddCommGroup U] [Module k U]
    (e : R →ₗ[k] R →ₗ[k] S) (he : Function.Surjective (TensorProduct.lift e)) (d : R ≃ₗ[k] T)
    (m : S →ₗ[k] T →ₗ[k] U) (hm : Function.Surjective (TensorProduct.lift m)) :
    Submodule.span k (Set.range fun p : R × R × R => m (e p.1 p.2.1) (d p.2.2)) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun z => ?_
  obtain ⟨z, rfl⟩ := hm z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul s t =>
    obtain ⟨w, rfl⟩ := he s
    obtain ⟨r, rfl⟩ := d.surjective t
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => exact Submodule.subset_span ⟨(p, q, r), by simp⟩
    | add v w hv hw =>
      simp only [TensorProduct.lift.tmul, map_add, LinearMap.add_apply] at hv hw ⊢
      exact Submodule.add_mem _ hv hw
  | add v w hv hw =>
    rw [map_add]
    exact Submodule.add_mem _ hv hw

namespace SepEdge

variable {gX gR g gX' gR' g' : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)}
  {x₁ y₁ x₂ y₂ : ((separableFunctor k).obj (2 : ℕ)).obj (op ⦋0⦌)}
  {R : Type u} [Ring R] [Algebra k R]

/-- **Whiskered zigzag.** -/
theorem isComposite_whiskered (hG : IsSegalCategories (separableFunctor k))
    (hS : LiftsVertices ((separableFunctor k).obj (1 : ℕ)) 1)
    (hS₂ : LiftsVertices ((separableFunctor k).obj (1 : ℕ)) 2)
    (h₁ : Labels.IsPartition
      (Labels.preimage gX.hom.toFun gX.hom.map_point (Labels.single (0 : Fin 1)))
      (Labels.preimage gR.hom.toFun gR.hom.map_point (Labels.single (0 : Fin 1)))
      (Labels.preimage g.hom.toFun g.hom.map_point (Labels.single (0 : Fin 1))))
    (h₂ : Labels.IsPartition
      (Labels.preimage gX'.hom.toFun gX'.hom.map_point (Labels.single (0 : Fin 1)))
      (Labels.preimage gR'.hom.toFun gR'.hom.map_point (Labels.single (0 : Fin 1)))
      (Labels.preimage g'.hom.toFun g'.hom.map_point (Labels.single (0 : Fin 1))))
    (F₁ : FramedEdge ((separableFunctor k).obj (2 : ℕ)) x₁ y₁)
    {H : SepEdge (pairPoint gX x₁) (pairPoint gX y₁)} (φ₁ : pairPoint gR x₁ ≅ pairPoint gR y₁)
    (h₁X : (F₁.map ((separableFunctor k).map gX)).Rel H)
    (h₁R : (F₁.map ((separableFunctor k).map gR)).Rel (FramedEdge.const φ₁))
    (F₂ : FramedEdge ((separableFunctor k).obj (2 : ℕ)) x₂ y₂)
    {E : SepEdge (pairPoint gX' x₂) (pairPoint gX' y₂)}
    (φ₂ : pairPoint gR' x₂ ≅ pairPoint gR' y₂)
    (h₂X : (F₂.map ((separableFunctor k).map gX')).Rel E)
    (h₂R : (F₂.map ((separableFunctor k).map gR')).Rel (FramedEdge.const φ₂))
    (hmid : pairPoint g y₁ = pairPoint g' x₂)
    (f : R ≃ₗ[k] H.car) (e : R →ₗ[k] R →ₗ[k] (sepAlg (pairPoint gX y₁)).carrier)
    (he : Function.Surjective (TensorProduct.lift e))
    (hH : ∀ x p q, H.ract (f x) (e p q) = f (q * x * p))
    (f' : R ≃ₗ[k] E.car) (e' : R →ₗ[k] R →ₗ[k] (sepAlg (pairPoint gX' x₂)).carrier)
    (hE : ∀ q t y, E.lact (e' q t) (f' y) = f' (t * y * q))
    (c₁ : R ≃ₐ[k] (sepAlg (pairPoint gR x₁)).carrier)
    (d₁ : R ≃ₐ[k] (sepAlg (pairPoint gR y₁)).carrier)
    (hφ₁ : ∀ r, sepAlgEquiv φ₁ (c₁ r) = d₁ r)
    (c₂ : R ≃ₐ[k] (sepAlg (pairPoint gR' x₂)).carrier)
    (d₂ : R ≃ₐ[k] (sepAlg (pairPoint gR' y₂)).carrier)
    (hφ₂ : ∀ r, sepAlgEquiv φ₂ (c₂ r) = d₂ r)
    (aa : R ≃ₐ[k] (sepAlg (pairPoint g x₁)).carrier)
    (ac : R ≃ₐ[k] (sepAlg (pairPoint g' y₂)).carrier) (ψ : pairPoint g x₁ ≅ pairPoint g' y₂)
    (hψ : ∀ r, sepAlgEquiv ψ (aa r) = ac r)
    (haa : ∀ r, aa r = pairProduct x₁ h₁ 1 (c₁ r))
    (hac : ∀ r, ac r = pairProduct y₂ h₂ 1 (d₂ r))
    (hmul : ∀ p q t, sepAlgEquiv (eqToIso hmid) (pairProduct y₁ h₁ (e p q) (d₁ t)) =
      pairProduct x₂ h₂ (e' q t) (c₂ p)) :
    HoArrow.IsComposite ((F₁.map ((separableFunctor k).map g)).arrow hS)
      ((F₂.map ((separableFunctor k).map g')).arrow hS) ((FramedEdge.const ψ).arrow hS) := by
  obtain ⟨u, hu, hul, hur⟩ := exists_pairing_const h₁ F₁ φ₁ h₁X h₁R f c₁ d₁ hφ₁
  obtain ⟨v, hv, hvl, hvr⟩ := exists_pairing_const h₂ F₂ φ₂ h₂X h₂R f' c₂ d₂ hφ₂
  let E₁ : SepEdge (pairPoint g x₁) (pairPoint g y₁) := F₁.map ((separableFunctor k).map g)
  let E₂ : SepEdge (pairPoint g' x₂) (pairPoint g' y₂) := F₂.map ((separableFunctor k).map g')
  let E₂' : SepEdge (pairPoint g y₁) (pairPoint g' y₂) :=
    E₂.reframe (eqToIso hmid.symm) (eqToIso rfl)
  rw [← FramedEdge.arrow_reframe_eqToIso hS E₂ hmid.symm rfl]
  let w : R →ₗ[k] R →ₗ[k] R →ₗ[k] (sepAlg (pairPoint g y₁)).carrier :=
    e.compr₂ ((pairProduct y₁ h₁).compl₂ d₁.toLinearEquiv.toLinearMap)
  have hv' : Function.Bijective (TensorProduct.lift v.flip) := by
    rw [show TensorProduct.lift v.flip =
      TensorProduct.lift v ∘ₗ (TensorProduct.comm k R R).toLinearMap from
        TensorProduct.ext' fun _ _ => rfl]
    exact hv.comp (TensorProduct.comm k R R).bijective
  refine isComposite_const_of_zigzag hG hS hS₂ (E₁ := E₁) (E₂ := E₂') aa ac ψ hψ u hu
    (show R →ₗ[k] R →ₗ[k] E₂'.car from v.flip) hv' w
    (span_range_triple e he d₁.toLinearEquiv (pairProduct y₁ h₁)
      ((ObjectProperty.FullSubcategory.obj y₁).bijective h₁ (le_refl (0 : Fin 1))).surjective)
    (fun x z p q t => hur (e p q) t x (q * x * p) z (hH x p q)) (fun p q t s y => ?_)
    (fun r x z => ?_) (fun s y r => ?_)
  · have key : E₂'.lact (w p q t) (v y s) =
        E₂.lact (pairProduct x₂ h₂ (e' q t) (c₂ p)) (v y s) := by
      rw [← hmul p q t]
      refine Eq.trans ?_ (lact_reframe E₂ (eqToIso hmid.symm) (eqToIso rfl) _ _)
      refine congrArg (fun a => SepEdge.lact E₂' a (v y s)) (sepVec_injective ?_)
      exact ((sepVec_eqToIso hmid.symm _).trans (sepVec_eqToIso hmid _)).symm
    exact key.trans (hvl (e' q t) p y (t * y * q) s (hE q t y))
  · rw [haa]
    exact hul 1 r x x z (lact_one H (f x))
  · have key : E₂'.ract (v y s) (ac r) = E₂.ract (v y s) (ac r) := by
      refine Eq.trans ?_ (ract_reframe E₂ (eqToIso hmid.symm) (eqToIso rfl) _ _)
      exact congrArg (SepEdge.ract E₂' (v y s)) (sepVec_injective (sepVec_eqToIso rfl _).symm)
    refine key.trans ?_
    rw [hac]
    exact hvr 1 r y y s (ract_one E (f' y))

end SepEdge

end StandardForms.AnySize.Algebras
