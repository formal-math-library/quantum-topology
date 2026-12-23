/-
The readers of the exchange of the curves of a torus.
-/
import Canon.Lemmas.TensorCat.Premodular
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Field
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Pairing
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Union.Space

/-!
# The S-move from the pairing of the two solid tori

Cutting the torus open along the seam gives maps back to the spaces of the three-holed sphere,
which kill all summands but one and see that one faithfully.  When the caps see the exchange of
the curves followed by these maps as the loop maps, the S-move follows.

## Main results

* `BordismPresentation.ModularFunctor.HasInvariantValue.sMove_of_pairing`.
-/

open BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory DGGPR TensorCat
open scoped DirectSum

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  [IsFusion ℂ C] {θ : 𝟭 C ≅ 𝟭 C} [Fintype (TensorCat.SimpleClass C)] {I : InvariantData θ}
  {D : ℂ} {Th : GraphTheory C}

/-- The colours of a labelling by simple classes. -/
abbrev outColours {S : ParametrizedSurface} (l : S.index → TensorCat.SimpleClass C) : S.index → C :=
  fun i => (l i).out

/-- **The S-move from the pairing.**  With `K q` the maps which cut the torus open, killing the
summands of the other labels and faithful on that of `q`, and with the exchange paired by the caps
as the loop maps, the class of the three twists acts by the loop maps. -/
theorem HasInvariantValue.sMove_of_pairing (h : IsModular ℂ θ)
    (hD : D ^ 2 = premodularDim ℂ θ) (hT : HasInvariantValue I D Th) (M : CGP.UnitBall.Model)
    (hθ : RespectsEval θ Th) {S T : ParametrizedSurface} [Subsingleton T.index] {a b : S.index}
    (G : Gluing S a b T)
    (glue : ∀ (l : T.index → TensorCat.SimpleClass C) (p q : TensorCat.SimpleClass C)
      (_ : q.out ⊗ p.out ⟶ 𝟙_ C), Th.space S (glueLab G p q l) →ₗ[ℂ] Th.space T l)
    (P : StandardSphere S 3)
    (sphereIso : ∀ l : S.index → TensorCat.SimpleClass C,
      Th.space S l ≃ₗ[ℂ] (𝟙_ C ⟶ tensorWord (List.ofFn fun k => (l (P.order k)).out)))
    (hvec : ∀ l u, (sphereIso l).symm u =
      Th.functor.map (cylinderMor (wordModel P) (model S) (Morphism.id S) (outColours l))
        (wordVec P (outColours l) M hθ (allProjective h) (by norm_num) u))
    (σ : TensorCat.SimpleClass C → TensorCat.SimpleClass C)
    (d : ∀ p : TensorCat.SimpleClass C, (p.out)ᘁ ≅ (σ p).out)
    (l : T.index → TensorCat.SimpleClass C) (V : C)
    (ht : ∀ q, [V, q.out, (σ q).out] =
      List.ofFn fun k => (glueLab G q (σ q) l (P.order k)).out)
    (hbij : open Classical in Function.Bijective (DirectSum.toModule ℂ
      (TensorCat.SimpleClass C) (Th.space T l) (torusSummand G glue P sphereIso σ d l V ht)))
    (f A B B₁ X : Morphism T T) (hf : f = A.comp (B.comp A)) (hXA : X.comp A = B₁.comp X)
    (hXXA : (X.comp X).comp A = A.comp (X.comp X))
    (hshift : ∀ x, endMap Th.spaceMap B₁ l x =
      (D / gaussSum ℂ θ (-1)) • endMap Th.spaceMap B l x)
    (hA : ∀ j u, endMap Th.spaceMap A l (torusSummand G glue P sphereIso σ d l V ht j u) =
      twistScalar ℂ θ j.out • torusSummand G glue P sphereIso σ d l V ht j u)
    (K : ∀ q, Th.space T l →ₗ[ℂ] Th.space S (glueLab G q (σ q) l))
    (hK : ∀ q j, q ≠ j → ∀ u, K q (torusSummand G glue P sphereIso σ d l V ht j u) = 0)
    (hKb : ∀ q, Function.Bijective fun u =>
      K q (torusSummand G glue P sphereIso σ d l V ht q u))
    (hN : ∀ p q u φ, Th.closeFun
        (cylinderMor (model S) (wordModel P) (Morphism.id S)
            (outColours (glueLab G q (σ q) l)) ≫
          wordCap M P (outColours (glueLab G q (σ q) l)) φ)
        (K q (endMap Th.spaceMap X l (torusSummand G glue P sphereIso σ d l V ht p u))) =
      D⁻¹ * I.modTrace ⟨_, allProjective h _⟩ (φ ≫ u ≫ loopWord θ V p.out q.out ≫
        V ◁ q.out ◁ ((d q).hom ▷ 𝟙_ C) ≫ eqToHom (congrArg tensorWord (ht q))))
    (p : TensorCat.SimpleClass C)
    (hs : [V, p.out, (σ p).out] = List.ofFn fun k =>
      (glueLab G p (σ p) (fun c => l (f.perm c)) (P.order k)).out)
    (u : 𝟙_ C ⟶ tensorWord [V, p.out, (σ p).out]) :
    Th.spaceMap f l (glue _ p (σ p) ((d p).inv ▷ p.out ≫ ε_ p.out (p.out)ᘁ)
        ((sphereIso _).symm (u ≫ eqToHom (congrArg tensorWord hs)))) =
      ∑ q : TensorCat.SimpleClass C, glue l q (σ q) ((d q).inv ▷ q.out ≫ ε_ q.out (q.out)ᘁ)
        ((sphereIso _).symm ((ribbonScalarDim ℂ θ q.out / D) •
          (u ≫ V ◁ p.out ◁ ((d p).inv ▷ 𝟙_ C) ≫ loopWord θ V p.out q.out ≫
            V ◁ q.out ◁ ((d q).hom ▷ 𝟙_ C) ≫ eqToHom (congrArg tensorWord (ht q))))) := by
  have hD0 : D ≠ 0 := fun h0 => by
    rw [h0, zero_pow two_ne_zero] at hD
    exact h.premodularDim_ne_zero ℂ hD.symm
  -- caps read the vectors
  have read : ∀ q (x : Th.space S (glueLab G q (σ q) l))
      (v : 𝟙_ C ⟶ tensorWord (List.ofFn fun k => (glueLab G q (σ q) l (P.order k)).out)),
      (∀ φ, Th.closeFun (cylinderMor (model S) (wordModel P) (Morphism.id S)
          (outColours (glueLab G q (σ q) l)) ≫
          wordCap M P (outColours (glueLab G q (σ q) l)) φ) x =
        D⁻¹ * I.modTrace ⟨_, allProjective h _⟩ (φ ≫ v)) → sphereIso _ x = v := by
    intro q x v hx
    obtain ⟨w, rfl⟩ := (sphereIso _).symm.surjective x
    rw [LinearEquiv.apply_symm_apply]
    refine hT.eq_of_forall_closeFun_wordVec h hD0 M hθ P (outColours (glueLab G q (σ q) l))
      (by norm_num) fun φ => ?_
    refine Eq.trans ?_ (hx φ)
    rw [hvec]
    set c := cylinderMor (wordModel P) (model S) (Morphism.id S)
      (outColours (glueLab G q (σ q) l))
    set c' := cylinderMor (model S) (wordModel P) (Morphism.id S)
      (outColours (glueLab G q (σ q) l))
    have hc : c ≫ c' = 𝟙 _ :=
      (cylinderMor_id_comp (wordModel P) (model S) (wordModel P) (Morphism.id S) _).trans
        (cylinderMor_id _ _)
    symm
    show (Th.functor.map c ≫ Th.functor.map (c' ≫ wordCap M P _ φ) ≫ Th.monoidal.εIso.inv) _ = _
    refine congrArg (fun ψ : Th.functor.obj ⟨(wordModel P).decorate
      (outColours (glueLab G q (σ q) l))⟩ ⟶ _ =>
        ψ (wordVec P _ M hθ (allProjective h) (by norm_num) w)) ?_
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    refine (Th.functor.map_comp _ _).symm.trans (congrArg Th.functor.map ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hc).trans (Category.id_comp _))
  -- the readers
  let W : ∀ q : TensorCat.SimpleClass C,
      tensorWord [V, q.out, (q.out)ᘁ] ≅
        tensorWord (List.ofFn fun k => (glueLab G q (σ q) l (P.order k)).out) := fun q =>
    whiskerLeftIso V (whiskerLeftIso q.out (whiskerRightIso (d q) (𝟙_ C))) ≪≫
      eqToIso (congrArg tensorWord (ht q))
  let k : ∀ q : TensorCat.SimpleClass C,
      Th.space T l →ₗ[ℂ] (𝟙_ C ⟶ tensorWord [V, q.out, (q.out)ᘁ]) := fun q =>
    Linear.rightComp ℂ (𝟙_ C) (W q).inv ∘ₗ (sphereIso _).toLinearMap ∘ₗ K q
  let Ψ : ∀ q : TensorCat.SimpleClass C,
      Th.space T l →ₗ[ℂ] (𝟙_ C ⟶ tensorWord [V, q.out, (q.out)ᘁ]) := fun q =>
    (ribbonScalarDim ℂ θ q.out / D) • k q
  have hc : ∀ q : TensorCat.SimpleClass C, ribbonScalarDim ℂ θ q.out / D ≠ 0 := fun q =>
    div_ne_zero (ribbonScalarDim_ne_zero ℂ θ q.out) hD0
  refine sMove_of_exchange h hD Th.spaceMap (fun g f l x => Th.spaceMap_comp g f l x) G glue P
    sphereIso σ d l V ht hbij f A B B₁ X hf hXA hXXA hshift hA Ψ ?_ ?_ ?_ p hs u
  · intro q j hqj v
    show (_ : ℂ) • (sphereIso _ (K q _) ≫ (W q).inv) = 0
    rw [hK q j hqj v, map_zero, Limits.zero_comp, smul_zero]
  · intro q
    refine ((LinearEquiv.smulOfNeZero ℂ (𝟙_ C ⟶ tensorWord [V, q.out, (q.out)ᘁ]) _
      (hc q)).bijective).comp ?_
    exact ((Iso.homToEquiv (W q).symm).bijective.comp (sphereIso _).bijective).comp (hKb q)
  · intro p q v
    show (_ : ℂ) • (sphereIso _ (K q _) ≫ (W q).inv) = _
    rw [read q _ (v ≫ loopWord θ V p.out q.out ≫ (W q).hom) fun φ => hN p q v φ]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

end BordismPresentation.ModularFunctor

end
