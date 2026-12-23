import Mathlib.Topology.Homotopy.Lifting
import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Canon.Topology.Covering.Deck
import Canon.Topology.Homotopy.UnderOver

universe u v

open CategoryTheory

noncomputable section

variable {E : Type u} {Y : Type v} [TopologicalSpace E] [TopologicalSpace Y]

/-- The quotient functor `Top → hU`; `[X, Ỹ]` is `(hU).obj (TopCat.of X) ⟶ (hU).obj (TopCat.of E)`.
-/
local notation "hU" => CategoryTheory.Quotient.functor TopCat.homotopic

/-- The group of deck transformations of `p : Ỹ → Y` acts on `[X, Ỹ]`, the homotopy classes of
maps `X → Ỹ`, by post-composition: `τ • [f] = [τ ∘ f]`, i.e. `[f] ≫ [τ]` in `hU`.

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §6.16.1.
See more: Friedl, Algebraic topology I-VI; Aaltonen, Monodromy representations of completed coverings,
arXiv:1406.6484; Nicolaescu, Lectures on the Geometry of Manifolds, Definition 6.2.10.
Catalogue: ht-con-action-of-pi-1-y-y0-on-x-y-by-post-composition-with-deck-tra. -/
abbrev deckTransformations.postcompAction (p : E → Y) (X : Type u) [TopologicalSpace X] :
    MulAction (deckTransformations p) ((hU).obj (TopCat.of X) ⟶ (hU).obj (TopCat.of E)) where
  smul τ f := f ≫ (hU).map (TopCat.ofHom ((τ : E ≃ₜ E) : C(E, E)))
  one_smul f := by
    change f ≫ (hU).map (𝟙 _) = f
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
  mul_smul τ σ f := by
    change f ≫ (hU).map
        (TopCat.ofHom ((σ : E ≃ₜ E) : C(E, E)) ≫ TopCat.ofHom ((τ : E ≃ₜ E) : C(E, E))) =
      (f ≫ (hU).map (TopCat.ofHom ((σ : E ≃ₜ E) : C(E, E)))) ≫
        (hU).map (TopCat.ofHom ((τ : E ≃ₜ E) : C(E, E)))
    rw [CategoryTheory.Functor.map_comp, Category.assoc]

namespace IsCoveringMap

variable {p : E → Y} [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] {y₀ : Y}

/-- The identification of `π₁(Y, y₀)` with the deck transformations of the universal cover
`p : Ỹ → Y`, based at `ỹ₀ ∈ p⁻¹(y₀)`. The class `[α]` goes to the unique lift `τ_α : Ỹ → Ỹ` of `p`
with `τ_α(ỹ₀) = α̃(1)`, where `α̃` lifts `α` from `ỹ₀`. It is a homomorphism for the field's product
on `π₁` (first `α`, then `β`) and composition of deck transformations: `τ_{α·β} = τ_α ∘ τ_β`.

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §6.16.1.
See more: Friedl, Algebraic topology I-VI; Aaltonen, Monodromy representations of completed coverings,
arXiv:1406.6484; Nicolaescu, Lectures on the Geometry of Manifolds, Definition 6.2.10.
Catalogue: ht-con-action-of-pi-1-y-y0-on-x-y-by-post-composition-with-deck-tra. -/
def loopDeckHom (cov : IsCoveringMap p) (e₀ : p ⁻¹' {y₀}) :
    FundamentalGroup.Concat Y y₀ →* deckTransformations p :=
  have ex (g : FundamentalGroup.Concat Y y₀) :=
    cov.existsUnique_continuousMap_lifts ⟨p, cov.continuous⟩ e₀.1 (cov.monodromy g.unop e₀).1
      (Eq.trans (cov.monodromy g.unop e₀).2 e₀.2.symm)
  let τ (g : FundamentalGroup.Concat Y y₀) : C(E, E) := (ex g).exists.choose
  have comm (φ : C(E, E)) (hφ : ∀ e, p (φ e) = p e) (γ : Path.Homotopic.Quotient y₀ y₀)
      (e : p ⁻¹' {y₀}) : φ (cov.monodromy γ e) = cov.monodromy γ ⟨φ e, (hφ e).trans e.2⟩ := by
    have hP : (⟨p, cov.continuous⟩ : C(E, Y)).comp φ = ⟨p, cov.continuous⟩ := ContinuousMap.ext hφ
    have key : ∀ f : C(E, Y), f = ⟨p, cov.continuous⟩ →
        (cov.liftPathQuotient γ e).map f ≍ (cov.liftPathQuotient γ e).map ⟨p, cov.continuous⟩ := by
      rintro _ rfl; exact HEq.rfl
    refine congrArg Subtype.val (cov.monodromy_eq_of_map_eq (ex := ⟨φ e, (hφ e).trans e.2⟩)
      (ey := ⟨φ (cov.monodromy γ e), (hφ _).trans (cov.monodromy γ e).2⟩)
      ((cov.liftPathQuotient γ e).map φ) ?_).symm
    exact eq_of_heq ((heq_of_eq (Path.Homotopic.Quotient.map_comp (p := cov.liftPathQuotient γ e)
      (f := φ) (g := ⟨p, cov.continuous⟩)).symm).trans ((key _ hP).trans
        ((heq_of_eq (cov.map_liftPathQuotient γ e)).trans
          ((Path.Homotopic.Quotient.cast_heq _ _).trans
            (Path.Homotopic.Quotient.cast_heq _ _).symm))))
  have hp (g) (e : E) : p (τ g e) = p e := congrFun (ex g).exists.choose_spec.2 e
  have hmul (g h) : τ (g * h) = (τ g).comp (τ h) := by
    refine ((ex (g * h)).unique (y₁ := (τ g).comp (τ h))
      ⟨?_, funext fun e => (hp g (τ h e)).trans (hp h e)⟩ (ex (g * h)).exists.choose_spec).symm
    calc τ g (τ h e₀) = τ g (cov.monodromy h.unop e₀) := congrArg (τ g) (ex h).exists.choose_spec.1
      _ = cov.monodromy h.unop ⟨τ g e₀, (hp g e₀).trans e₀.2⟩ := comm (τ g) (hp g) h.unop e₀
      _ = cov.monodromy h.unop (cov.monodromy g.unop e₀) :=
        congrArg (fun e => (cov.monodromy h.unop e : E)) (Subtype.ext (ex g).exists.choose_spec.1)
      _ = cov.monodromy (g * h).unop e₀ :=
        congrArg Subtype.val (cov.monodromy_trans_apply g.unop h.unop e₀).symm
  have hone : τ 1 = ContinuousMap.id E :=
    (ex 1).unique (ex 1).exists.choose_spec
      ⟨congrArg Subtype.val (congrFun cov.monodromy_refl e₀).symm, rfl⟩
  have hinv (g) : (τ g⁻¹).comp (τ g) = ContinuousMap.id E :=
    (hmul g⁻¹ g).symm.trans ((congrArg τ (inv_mul_cancel g)).trans hone)
  have hinv' (g) : (τ g).comp (τ g⁻¹) = ContinuousMap.id E :=
    (hmul g g⁻¹).symm.trans ((congrArg τ (mul_inv_cancel g)).trans hone)
  { toFun g := ⟨{ toFun := τ g, invFun := τ g⁻¹
                  left_inv e := DFunLike.congr_fun (hinv g) e
                  right_inv e := DFunLike.congr_fun (hinv' g) e
                  continuous_toFun := (τ g).continuous
                  continuous_invFun := (τ g⁻¹).continuous }, funext (hp g)⟩
    map_one' := Subtype.ext (Homeomorph.ext fun e => DFunLike.congr_fun hone e)
    map_mul' g h := Subtype.ext (Homeomorph.ext fun e => DFunLike.congr_fun (hmul g h) e) }

/-- The action of `π₁(Y, y₀)` on `[X, Ỹ]` through the deck transformations of the universal cover
`p : Ỹ → Y`: `[α]·[f] = [τ_α ∘ f]`, where `τ_α = loopDeckHom cov ỹ₀ [α]`. It is the
post-composition action of the deck group pulled back along `loopDeckHom`.

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §6.16.1.
See more: Friedl, Algebraic topology I-VI; Aaltonen, Monodromy representations of completed coverings,
arXiv:1406.6484; Nicolaescu, Lectures on the Geometry of Manifolds, Definition 6.2.10.
Catalogue: ht-con-action-of-pi-1-y-y0-on-x-y-by-post-composition-with-deck-tra. -/
abbrev loopPostcompAction (cov : IsCoveringMap p) (e₀ : p ⁻¹' {y₀}) (X : Type u)
    [TopologicalSpace X] :
    MulAction (FundamentalGroup.Concat Y y₀) ((hU).obj (TopCat.of X) ⟶ (hU).obj (TopCat.of E)) :=
  letI := deckTransformations.postcompAction p X
  MulAction.compHom _ (cov.loopDeckHom e₀)

end IsCoveringMap

end
