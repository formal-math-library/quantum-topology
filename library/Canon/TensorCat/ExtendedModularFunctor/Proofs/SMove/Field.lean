/-
The S-move of a family of spaces from an exchange of two crossing curves.
-/
import Canon.Lemmas.BordismPresentation.ModularFunctor.SMoveAlgebra
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Action

/-!
# The S-move from the exchange of the curves

For spaces, maps, gluing maps and sphere isomorphisms on a torus with one circle, the morphism of
the three twists acts by the loop maps when the twist along the seam multiplies the summands by
the twists, a morphism `X` exchanges the two curves with square commuting with the first twist,
the weight one multiplies by `r / τ⁻`, and some functionals read `X` as the loop operator.

## Main results

* `BordismPresentation.ModularFunctor.sMove_of_exchange`.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat
open BordismB BordismB.ParametrizedSurface
open scoped DirectSum

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [IsFusion ℂ C] [Fintype (SimpleClass C)] {θ : 𝟭 C ≅ 𝟭 C}
  {space : ∀ S : ParametrizedSurface, (S.index → SimpleClass C) → FGModuleCat.{0} ℂ}

/-- **The S-move.**  With `A`, `B`, `B₁`, `X` the classes of the first twist, the second twist,
the second twist with the weight of the exchange, and the exchange, the class `f = A B A` acts by
the loop maps. -/
theorem sMove_of_exchange (h : IsModular ℂ θ) {r : ℂ} (hr : r ^ 2 = premodularDim ℂ θ)
    (map : ∀ {S T : ParametrizedSurface} (f : Morphism S T) (l : T.index → SimpleClass C),
      space S (fun i => l (f.perm i)) ≃ₗ[ℂ] space T l)
    (hcomp : ∀ {S T U : ParametrizedSurface} (g : Morphism T U) (f : Morphism S T)
      (l : U.index → SimpleClass C) (x : space S fun i => l (g.perm (f.perm i))),
      map (g.comp f) l x = map g l (map f (fun j => l (g.perm j)) x))
    {S T : ParametrizedSurface} [Subsingleton T.index] {a b : S.index} (G : Gluing S a b T)
    (glue : ∀ (l : T.index → SimpleClass C) (p q : SimpleClass C) (_ : q.out ⊗ p.out ⟶ 𝟙_ C),
      space S (glueLab G p q l) →ₗ[ℂ] space T l)
    (P : StandardSphere S 3)
    (sphereIso : ∀ l : S.index → SimpleClass C,
      space S l ≃ₗ[ℂ] (𝟙_ C ⟶ tensorWord (List.ofFn fun k => (l (P.order k)).out)))
    (σ : SimpleClass C → SimpleClass C) (d : ∀ p : SimpleClass C, (p.out)ᘁ ≅ (σ p).out)
    (l : T.index → SimpleClass C) (V : C)
    (ht : ∀ q, [V, q.out, (σ q).out] =
      List.ofFn fun k => (glueLab G q (σ q) l (P.order k)).out)
    (hbij : open Classical in Function.Bijective (DirectSum.toModule ℂ (SimpleClass C) (space T l)
      (torusSummand G glue P sphereIso σ d l V ht)))
    (f A B B₁ X : Morphism T T) (hf : f = A.comp (B.comp A)) (hXA : X.comp A = B₁.comp X)
    (hXXA : (X.comp X).comp A = A.comp (X.comp X))
    (hshift : ∀ x, endMap map B₁ l x = (r / gaussSum ℂ θ (-1)) • endMap map B l x)
    (hA : ∀ j u, endMap map A l (torusSummand G glue P sphereIso σ d l V ht j u) =
      twistScalar ℂ θ j.out • torusSummand G glue P sphereIso σ d l V ht j u)
    (Ψ : ∀ q : SimpleClass C, space T l →ₗ[ℂ] (𝟙_ C ⟶ tensorWord [V, q.out, (q.out)ᘁ]))
    (hΨ : ∀ q j, q ≠ j → ∀ u, Ψ q (torusSummand G glue P sphereIso σ d l V ht j u) = 0)
    (hΨb : ∀ q, Function.Bijective fun u =>
      Ψ q (torusSummand G glue P sphereIso σ d l V ht q u))
    (hX : ∀ p q u, Ψ q (endMap map X l (torusSummand G glue P sphereIso σ d l V ht p u)) =
      (ribbonScalarDim ℂ θ q.out / r) • (u ≫ loopWord θ V p.out q.out))
    (p : SimpleClass C)
    (hs : [V, p.out, (σ p).out] = List.ofFn fun k =>
      (glueLab G p (σ p) (fun c => l (f.perm c)) (P.order k)).out)
    (u : 𝟙_ C ⟶ tensorWord [V, p.out, (σ p).out]) :
    map f l (glue _ p (σ p) ((d p).inv ▷ p.out ≫ ε_ p.out (p.out)ᘁ)
        ((sphereIso _).symm (u ≫ eqToHom (congrArg tensorWord hs)))) =
      ∑ q : SimpleClass C, glue l q (σ q) ((d q).inv ▷ q.out ≫ ε_ q.out (q.out)ᘁ)
        ((sphereIso _).symm ((ribbonScalarDim ℂ θ q.out / r) •
          (u ≫ V ◁ p.out ◁ ((d p).inv ▷ 𝟙_ C) ≫ loopWord θ V p.out q.out ≫
            V ◁ q.out ◁ ((d q).hom ▷ 𝟙_ C) ≫ eqToHom (congrArg tensorWord (ht q))))) := by
  classical
  have hg : gaussSum ℂ θ (-1) ≠ 0 := by
    intro h0
    have h1 := h.gaussSum_mul_gaussSum ℂ
    rw [h0, mul_zero] at h1
    exact h.premodularDim_ne_zero ℂ h1.symm
  have hr0 : r ≠ 0 := fun h0 => by
    rw [h0, zero_pow two_ne_zero] at hr
    exact h.premodularDim_ne_zero ℂ hr.symm
  set κ := r / gaussSum ℂ θ (-1)
  have hκ : κ ≠ 0 := div_ne_zero hr0 hg
  have hB : ∀ y, endMap map B l y =
      κ⁻¹ • endMap map X l (endMap map A l ((endMap map X l).symm y)) := fun y => by
    rw [← endMap_comp map hcomp, hXA, endMap_comp map hcomp, LinearEquiv.apply_symm_apply,
      hshift, smul_smul, inv_mul_cancel₀ hκ, one_smul]
  have key := apply_eq_sum_loopWord h hr V _ hbij (endMap map A l) (endMap map X l) hA
    (fun x => by
      rw [← endMap_comp map hcomp X X l, ← endMap_comp map hcomp X X l,
        ← endMap_comp map hcomp (X.comp X) A, hXXA, endMap_comp map hcomp])
    Ψ hΨ hΨb hX (endMap map f l) κ⁻¹ (inv_mul_cancel₀ hκ)
    (fun x => by
      rw [hf, endMap_comp map hcomp, endMap_comp map hcomp, hB, map_smul])
    p (u ≫ V ◁ p.out ◁ ((d p).inv ▷ 𝟙_ C))
  have hlf : l = fun c => l (f.perm c) := funext fun _ => congrArg l (Subsingleton.elim _ _)
  have hu : (u ≫ V ◁ p.out ◁ ((d p).inv ▷ 𝟙_ C)) ≫ V ◁ p.out ◁ ((d p).hom ▷ 𝟙_ C) = u := by
    erw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
      ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, MonoidalCategory.whiskerLeft_id,
      MonoidalCategory.whiskerLeft_id, Category.comp_id]
  have hv : torusSummand G glue P sphereIso σ d l V ht p
        (u ≫ V ◁ p.out ◁ ((d p).inv ▷ 𝟙_ C)) =
      gluedVec G glue P sphereIso l p (σ p) ((d p).inv ▷ p.out ≫ ε_ p.out (p.out)ᘁ)
        (u ≫ eqToHom (congrArg tensorWord (ht p))) :=
    congrArg (fun v => glue l p (σ p) _ ((sphereIso _).symm v))
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hu))
  rw [hv, endMap, LinearEquiv.trans_apply,
    gluedVec_congr G glue P sphereIso hlf p (σ p) _ (L := [V, p.out, (σ p).out]) u (ht p) hs] at key
  refine key.trans (Finset.sum_congr rfl fun q _ => ?_)
  refine congrArg (fun v => glue l q (σ q) _ ((sphereIso _).symm v)) ?_
  show ((_ : ℂ) • _) ≫ _ = _
  rw [Linear.smul_comp]
  simp only [Category.assoc]
  exact congrArg _ (Category.assoc u _ _)

end BordismPresentation.ModularFunctor

end
