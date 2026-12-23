/-
Tests for families of homotopy coherent diagrams.
-/
import Canon.Published3.HomotopyCoherent.DiagramFamily

/-!
# Tests for families of homotopy coherent diagrams

Every map to the simplicial set of homotopy coherent diagrams comes from exactly one family.
-/

namespace Published3.DiagramFamilySanity

universe v u v' u'

open CategoryTheory MonoidalCategory SimplicialCategory Simplicial

variable {J : Type u'} [Category.{v'} J] {C : Type u} [Category.{v} C] [SimplicialCategory C]
  {X : SSet.{max u' v' u v}}

/-- A chain of arrows of `J × [n]` has the value of the family at the chain in `J` and at the
simplex of `X` of its chain in `[n]`. -/
theorem onChain_toCoherentDiagrams (g : NerveFamily J C X) {m n : ℕ} (x : X _⦋n⦌)
    (σ : ComposableArrows (J × Fin (n + 1)) m) :
    CoherentFunctor.onChain ((toCoherentDiagrams g).app (.op ⦋n⦌) x) σ =
      (g.app (.op ⦋m⦌) (⟨σ ⋙ CategoryTheory.Prod.fst J _⟩,
        X.map (SimplexCategory.mkHom (σ ⋙ CategoryTheory.Prod.snd J _).toOrderHom).op x)).down :=
  CoherentFunctor.onChain_ofNerve (nerveProdMap.{max u v} x ≫ g) σ

/-- The maps of a family at a chain of `J` and a simplex of `X` of the same dimension. -/
theorem onChain_diagonal (g : NerveFamily J C X) {n : ℕ} (x : X _⦋n⦌) (σ : ComposableArrows J n) :
    CoherentFunctor.onChain ((toCoherentDiagrams g).app (.op ⦋n⦌) x) (σ.prod' (𝟭 _)) =
      (g.app (.op ⦋n⦌) (⟨σ⟩, x)).down :=
  (onChain_toCoherentDiagrams g x _).trans
    (congrArg (fun y => (g.app (.op ⦋n⦌) (⟨σ⟩, y)).down) (X.map_id_apply (.op ⦋n⦌) x))

/-- Maps to the simplicial set of homotopy coherent diagrams are the same as families. -/
theorem bijective_toCoherentDiagrams :
    Function.Bijective (toCoherentDiagrams : NerveFamily J C X → _) := by
  refine ⟨fun g g' h => ?_, fun h => ?_⟩
  · ext m ⟨⟨σ⟩, x⟩
    refine congrArg ULift.up ((onChain_diagonal g (n := m.unop.len) x σ).symm.trans ?_)
    rw [h]
    exact onChain_diagonal g' x σ
  · let g : NerveFamily J C X :=
      { app m := ↾fun p => ⟨CoherentFunctor.onChain (h.app m p.2) (p.1.down.prod' (𝟭 _))⟩
        naturality m n θ := by
          ext ⟨⟨σ⟩, x⟩
          refine congrArg ULift.up ((congrArg (fun F => CoherentFunctor.onChain F _)
            (NatTrans.naturality_apply h θ x)).trans ?_)
          exact CoherentFunctor.onChain_reindex (h.app m x) θ.unop.toOrderHom (σ.prod' (𝟭 _)) }
    refine ⟨g, ?_⟩
    ext m x
    refine CoherentFunctor.ext_onChain fun τ =>
      (onChain_toCoherentDiagrams g (n := m.unop.len) x τ).trans ?_
    exact congrArg (fun F => CoherentFunctor.onChain F
      ((τ ⋙ CategoryTheory.Prod.fst J _).prod' (𝟭 _))) (NatTrans.naturality_apply h
        (SimplexCategory.mkHom (τ ⋙ CategoryTheory.Prod.snd J _).toOrderHom).op x)

/-- The pullback of a family along a map of the parameters. -/
theorem toCoherentDiagrams_comp {Y : SSet.{max u' v' u v}} (f : Y ⟶ X) (g : NerveFamily J C X) :
    toCoherentDiagrams (_ ◁ f ≫ g) = f ≫ toCoherentDiagrams g := by
  ext m y
  refine CoherentFunctor.ext_onChain fun {k} τ =>
    (onChain_toCoherentDiagrams (_ ◁ f ≫ g) (n := m.unop.len) y τ).trans
      (Eq.trans ?_ (onChain_toCoherentDiagrams g (n := m.unop.len) (f.app m y) τ).symm)
  exact congrArg (fun z => (g.app (.op ⦋k⦌) (⟨τ ⋙ CategoryTheory.Prod.fst J _⟩, z)).down)
    (NatTrans.naturality_apply f _ y)

/-- The triangles of the thickening of `0 < 1 < 2` have an evaluation, whether they commute or
not. -/
theorem exists_evaluation : ∃ g : NerveFamily (Fin 3) (SimplicialThickening (Fin 3))
    (coherentDiagrams _ _), toCoherentDiagrams g = 𝟙 _ :=
  bijective_toCoherentDiagrams.2 _

end Published3.DiagramFamilySanity
