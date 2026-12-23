/-
Tests for `Canon.Published2.InfinityPreoperad.Algebras`.
-/
import Canon.Published2.InfinityPreoperad.Algebras
import Canon.Lemmas.ChainFactorization.ModuleInclusion
import Canon.Lemmas.HigherCat.DeltaPowerTruthValues

/-!
# Tests for the tensor product of algebras

* The universal property of Construction 3.2.4.1 of the source: maps to `Alg_X(C)^⊗` are families of
  maps from `X` to `C` over the smash product that send marked edges to inert edges.
* For an ∞-operad `O` the algebras over `⟨1⟩` are the maps of ∞-operads from `O` to `C`.
* The restriction of an algebra along `f` has the value at `x` that the algebra has at `f x`.
-/

namespace Published2.InfinityPreoperad.AlgebrasSanity

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial SSet
  InfinityCat ChainFactorization

variable {C : SSet.{u}} (X : InfinityPreoperad.{u}) (q : C ⟶ NFin.{u})

/-- A constant map sends every edge to a degenerate edge. -/
private theorem const_app_edge {K Y : SSet.{u}} (v : K _⦋0⦌) (e : Y _⦋1⦌) :
    (SSet.const v : Y ⟶ K).app _ e = K.σ 0 v := by
  change K.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v = _
  rw [Subsingleton.elim (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (SimplexCategory.σ 0)]
  rfl

/-- The value at `x` of an algebra over the pointed set `⟨m⟩` lies over `⟨m⟩ ∧ x`. -/
theorem evaluation_comp :
    algebras.evaluation X q ≫ q = smashProj (algebras.proj X q) X.proj := by
  have h : uncurry (((algebras X q).ι ≫ pullback.snd _ _) ≫ smashMap X) =
      uncurry (((algebras X q).ι ≫ pullback.fst _ _) ≫ (ihom X.carrier).map q) := by
    rw [Category.assoc, Category.assoc, pullback.condition]
  have hs : uncurry (smashMap X) = (β_ _ _).hom ≫ smashProj (𝟙 _) X.proj := uncurry_curry _
  rw [uncurry_natural_left, hs, uncurry_natural_right] at h
  rw [algebras.evaluation, Category.assoc, ← h]
  rw [← BraidedCategory.braiding_naturality_left_assoc, SymmetricCategory.symmetry_assoc,
    smashProj, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.id_comp]
  rfl

/-- An algebra sends marked edges to inert edges. -/
theorem isInertEdgeOver_evaluation (v : (algebras X q : SSet.{u}) _⦋0⦌) (e : X.carrier _⦋1⦌)
    (he : e ∈ X.marked) :
    IsInertEdgeOver q ((algebras.evaluation X q).app _ ((algebras X q : SSet.{u}).σ 0 v, e)) := by
  have h := (vertex_mem_fullSubcomplex_iff _).1 v.2 _ he
  have h' := homVertexEquiv_symm_app_eq_lift_comp_uncurry
    ((algebras X q).ι ≫ pullback.fst _ _) v
  rw [← const_app_edge v e]
  exact (congrArg (fun g : X.carrier ⟶ C => IsInertEdgeOver q (g.app _ e)) h').mp h

/-- Maps to `Alg_X(C)^⊗` are the families of maps from `X` to `C` over the smash product that send
marked edges to inert edges at every vertex. -/
theorem existsUnique_lift {K : SSet.{u}} (k : K ⟶ NFin.{u}) (F : K ⊗ X.carrier ⟶ C)
    (hF : F ≫ q = smashProj k X.proj)
    (hF' : ∀ v : K _⦋0⦌, ∀ e ∈ X.marked, IsInertEdgeOver q (F.app _ (K.σ 0 v, e))) :
    ∃! f : K ⟶ (algebras X q : SSet.{u}),
      f ≫ algebras.proj X q = k ∧ f ▷ X.carrier ≫ algebras.evaluation X q = F := by
  have h : curry ((β_ _ _).hom ≫ F) ≫ (ihom X.carrier).map q = k ≫ smashMap X := by
    rw [smashMap, ← curry_natural_right, ← curry_natural_left, Category.assoc, hF,
      BraidedCategory.braiding_naturality_right_assoc]
    congr 2
  let g : K ⟶ families X q := pullback.lift _ k h
  have hg₁ : g ≫ pullback.fst _ _ = curry ((β_ _ _).hom ≫ F) := pullback.lift_fst _ _ _
  have hg₂ : g ≫ pullback.snd _ _ = k := pullback.lift_snd _ _ _
  have hg : Subcomplex.range g ≤ algebras X q := range_le_fullSubcomplex _ fun v e he => by
    have h' := homVertexEquiv_symm_app_eq_lift_comp_uncurry (g ≫ pullback.fst _ _) v
    have h'' := hF' v e he
    rw [← const_app_edge v e] at h''
    refine (congrArg (fun g : X.carrier ⟶ C => IsInertEdgeOver q (g.app _ e)) h').mpr ?_
    rw [hg₁, uncurry_curry]
    exact h''
  have he (f : K ⟶ (algebras X q : SSet.{u})) : f ▷ X.carrier ≫ algebras.evaluation X q =
      (β_ _ _).hom ≫ uncurry ((f ≫ (algebras X q).ι) ≫ pullback.fst _ _) := by
    rw [algebras.evaluation, BraidedCategory.braiding_naturality_left_assoc, ← uncurry_natural_left,
      Category.assoc]
  refine ⟨Subcomplex.lift g hg, ⟨hg₂, ?_⟩, fun f ⟨hf₁, hf₂⟩ => ?_⟩
  · rw [he, Subcomplex.lift_ι, hg₁, uncurry_curry, SymmetricCategory.symmetry_assoc]
  · rw [← cancel_mono (algebras X q).ι, Subcomplex.lift_ι]
    refine pullback.hom_ext ?_ ((Category.assoc _ _ _).trans (hf₁.trans hg₂.symm))
    rw [hg₁, ← hf₂, he, SymmetricCategory.symmetry_assoc, curry_uncurry]

/-! ### Algebras of an ∞-operad -/

private theorem smashProj_one {K O : SSet.{u}} (p : O ⟶ NFin.{u}) :
    smashProj (SSet.const (NFin.pt 1) : K ⟶ NFin.{u}) p = snd K O ≫ p := by
  ext Δ x
  let α : ComposableArrows FinPtd.{u} Δ.unop.len := p.app Δ x.2
  refine CategoryTheory.Functor.ext (fun i => ULift.ext _ _ (one_mul (α.obj i).card))
    fun i j h => ?_
  exact FinPtd.smash_map_one (α.map h)

/-- The algebras of an ∞-operad `O` over `⟨1⟩` are the maps of ∞-operads from `O` to `C`. -/
theorem isOperadMap_iff {O : SSet.{u}} {p : O ⟶ NFin.{u}} (hp : IsInfinityOperad p) (F : O ⟶ C) :
    IsOperadMap p q F ↔ ∃ v : (algebras (ofOperad hp) q : SSet.{u}) _⦋0⦌,
      (algebras.proj _ q).app _ v = NFin.pt 1 ∧
        lift (SSet.const v) (𝟙 O) ≫ algebras.evaluation (ofOperad hp) q = F := by
  constructor
  · rintro ⟨hF, hF'⟩
    obtain ⟨f, ⟨hf₁, hf₂⟩, -⟩ := existsUnique_lift (ofOperad hp) q
      (SSet.const (NFin.pt 1) : Δ[0] ⟶ NFin.{u}) (snd Δ[0] O ≫ F)
      ((Category.assoc _ _ _).trans ((congrArg (snd Δ[0] O ≫ ·) hF).trans (smashProj_one p).symm))
      fun v e he => hF' e he
    obtain ⟨v, rfl⟩ : ∃ v, f = SSet.const v :=
      ⟨yonedaEquiv f, yonedaEquiv.injective (yonedaEquiv_const _).symm⟩
    refine ⟨v, ?_, ?_⟩
    · rw [const_comp] at hf₁
      exact (yonedaEquiv_const _).symm.trans ((congrArg _ hf₁).trans (yonedaEquiv_const _))
    · have h : lift (SSet.const v) (𝟙 O) =
          lift (stdSimplex.isTerminalObj₀.from O) (𝟙 O) ≫ SSet.const v ▷ O := by
        rw [lift_whiskerRight, comp_const]
      rw [h, Category.assoc, hf₂, lift_snd_assoc, Category.id_comp]
  · rintro ⟨v, hv, rfl⟩
    refine ⟨?_, fun e he => ?_⟩
    · have h : lift (SSet.const v) (𝟙 O) = lift (𝟙 O) (𝟙 O) ≫ SSet.const v ▷ O := by
        rw [lift_whiskerRight, comp_const]
      have h' : (SSet.const v : O ⟶ _) ▷ O ≫ smashProj (algebras.proj (ofOperad hp) q) p =
          smashProj (SSet.const (NFin.pt 1)) p := by
        rw [smashProj, smashProj, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp,
          const_comp, hv]
      rw [Category.assoc, evaluation_comp, h, Category.assoc, h', smashProj_one, lift_snd_assoc,
        Category.id_comp]
    · have h := isInertEdgeOver_evaluation (ofOperad hp) q v e he
      rw [← const_app_edge v e] at h
      exact h

/-! ### Restriction -/

variable {X} {Y Z : InfinityPreoperad.{u}}

/-- Restriction lies over the nerve of pointed finite sets. -/
theorem restrict_proj (f : X ⟶ Y) :
    algebras.restrict q f ≫ algebras.proj X q = algebras.proj Y q := by
  have h : algebras.restrict q f ≫ (algebras X q).ι = (algebras Y q).ι ≫ families.restrict q f :=
    rfl
  rw [algebras.proj, ← Category.assoc, h, Category.assoc, families.restrict_snd, algebras.proj]

/-- The value of the restriction of an algebra at `x` is the value of the algebra at `f x`. -/
theorem restrict_evaluation (f : X ⟶ Y) :
    algebras.restrict q f ▷ X.carrier ≫ algebras.evaluation X q =
      (algebras Y q : SSet.{u}) ◁ f.map ≫ algebras.evaluation Y q := by
  have h : algebras.restrict q f ≫ (algebras X q).ι = (algebras Y q).ι ≫ families.restrict q f :=
    rfl
  rw [algebras.evaluation, BraidedCategory.braiding_naturality_left_assoc, ← uncurry_natural_left,
    ← Category.assoc, h, Category.assoc, families.restrict_fst, ← Category.assoc, uncurry_pre_app,
    algebras.evaluation, BraidedCategory.braiding_naturality_right_assoc]

end Published2.InfinityPreoperad.AlgebrasSanity
