import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.Family
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.PairBalancing
import Canon.PrTensor.Presentation.Proofs.Model.Multilinear

/-!
# Bifunctors out of two relative Deligne–Kelly products

A bifunctor on the targets of two balanced functors restricts to quadruples of objects, where it
carries a balancing over the pair of acting categories. For two relative Deligne–Kelly products,
a transformation of bifunctors cocontinuous and linear in each variable is the same as one of the
restrictions that respects these balancings, and every balanced bifunctor on quadruples,
cocontinuous and linear in each of the four objects, extends.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 3.2.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open scoped CategoryTheory.Prod

namespace BraidedDualizability.TensModel

open Canon

universe w v u u₁ u₁' u₂ u₂' u₃ u₃'

variable {k : Type w} [CommRing k]
  {D : Type u₁} [Category.{v} D] [MonoidalCategory D]
  {D' : Type u₁'} [Category.{v} D'] [MonoidalCategory D']
  {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction D M]
  {M' : Type u₂'} [Category.{v} M'] [Preadditive M'] [Linear k M'] [MonoidalRightAction D' M']
  {N : Type u₃} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction D N]
  {N' : Type u₃'} [Category.{v} N'] [Preadditive N'] [Linear k N'] [MonoidalLeftAction D' N']
  {R : Type u} [Category.{v} R] [Preadditive R] [Linear k R]
  {R' : Type u} [Category.{v} R'] [Preadditive R'] [Linear k R']
  {L : Type u} [Category.{v} L]

attribute [local instance] prodLeftAction prodRightAction

section Quadruples

variable (B : BalancedFunctor k D M N R) (B' : BalancedFunctor k D' M' N' R')

/-- A bifunctor on `R` and `R'` read on quadruples through the two balanced functors. -/
abbrev quadFunctor (H : R ⥤ R' ⥤ L) : M × M' ⥤ N × N' ⥤ L :=
  B.toFunctor.prod B'.toFunctor ⋙ prodFunctor ⋙
    (Functor.whiskeringRight (N × N') (R × R') L).obj (Functor.uncurry.obj H)

/-- The restricted bifunctor is balanced over `D × D'`, componentwise. -/
def quadBalancing (H : R ⥤ R' ⥤ L) : Balancing (D × D') (quadFunctor B B' H) where
  balance x c y := (Functor.uncurry.obj H).mapIso
    (Iso.prod (B.balance x.1 c.1 y.1) (B'.balance x.2 c.2 y.2))
  naturality_left f c y :=
    ((Functor.uncurry.obj H).map_comp _ _).symm.trans ((congrArg _ (Prod.ext
      (B.balance_naturality_left f.1 c.1 y.1) (B'.balance_naturality_left f.2 c.2 y.2))).trans
        ((Functor.uncurry.obj H).map_comp _ _))
  naturality_middle x _ _ g y :=
    ((Functor.uncurry.obj H).map_comp _ _).symm.trans ((congrArg _ (Prod.ext
      (B.balance_naturality_middle x.1 g.1 y.1) (B'.balance_naturality_middle x.2 g.2 y.2))).trans
        ((Functor.uncurry.obj H).map_comp _ _))
  naturality_right x c _ _ h :=
    ((Functor.uncurry.obj H).map_comp _ _).symm.trans ((congrArg _ (Prod.ext
      (B.balance_naturality_right x.1 c.1 h.1) (B'.balance_naturality_right x.2 c.2 h.2))).trans
        ((Functor.uncurry.obj H).map_comp _ _))
  pentagon x c c' y :=
    ((Functor.uncurry.obj H).map_comp _ _).symm.trans ((congrArg _ (Prod.ext
      (B.pentagon x.1 c.1 c'.1 y.1) (B'.pentagon x.2 c.2 c'.2 y.2))).trans
        (((Functor.uncurry.obj H).map_comp _ _).trans
          (congrArg (_ ≫ ·) ((Functor.uncurry.obj H).map_comp _ _))))
  triangle x y :=
    ((Functor.uncurry.obj H).map_comp _ _).symm.trans (congrArg _ (Prod.ext
      (B.triangle x.1 y.1) (B'.triangle x.2 y.2)))

variable (H : R ⥤ R' ⥤ L)

theorem quadBalancing_balFst (x : M × M') (d : D) (y : N × N') :
    ((quadBalancing B B' H).balFst x d y).hom =
      (H.map (B.balance x.1 d y.1).hom).app ((B'.toFunctor.obj x.2).obj y.2) := by
  refine (((congrArg (_ ≫ ·) ((Functor.uncurry.obj H).map_comp _ _).symm).trans
    ((Functor.uncurry.obj H).map_comp _ _).symm).trans (congrArg
      (Functor.uncurry.obj H).map (a₂ := (((B.balance x.1 d y.1).hom, 𝟙 _) :
        ((B.toFunctor.obj (x.1 ⊙ᵣ d)).obj y.1, (B'.toFunctor.obj x.2).obj y.2) ⟶
          ((B.toFunctor.obj x.1).obj (d ⊙ₗ y.1), (B'.toFunctor.obj x.2).obj y.2)))
      (Prod.ext ?_ ?_))).trans ?_
  · change (B.toFunctor.map (𝟙 (x.1 ⊙ᵣ d))).app y.1 ≫ (B.balance x.1 d y.1).hom ≫
      (B.toFunctor.obj x.1).map (𝟙 (d ⊙ₗ y.1)) = (B.balance x.1 d y.1).hom
    simp
  · change (B'.toFunctor.map (ρᵣ x.2).inv).app y.2 ≫ (B'.balance x.2 (𝟙_ D') y.2).hom ≫
      (B'.toFunctor.obj x.2).map (λₗ y.2).hom = 𝟙 _
    rw [B'.triangle, ← NatTrans.comp_app, ← Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, NatTrans.id_app]
  · simp

theorem quadBalancing_balSnd (x : M × M') (d : D') (y : N × N') :
    ((quadBalancing B B' H).balSnd x d y).hom =
      (H.obj ((B.toFunctor.obj x.1).obj y.1)).map (B'.balance x.2 d y.2).hom := by
  refine (((congrArg (_ ≫ ·) ((Functor.uncurry.obj H).map_comp _ _).symm).trans
    ((Functor.uncurry.obj H).map_comp _ _).symm).trans (congrArg
      (Functor.uncurry.obj H).map (a₂ := ((𝟙 _, (B'.balance x.2 d y.2).hom) :
        ((B.toFunctor.obj x.1).obj y.1, (B'.toFunctor.obj (x.2 ⊙ᵣ d)).obj y.2) ⟶
          ((B.toFunctor.obj x.1).obj y.1, (B'.toFunctor.obj x.2).obj (d ⊙ₗ y.2))))
      (Prod.ext ?_ ?_))).trans ?_
  · change (B.toFunctor.map (ρᵣ x.1).inv).app y.1 ≫ (B.balance x.1 (𝟙_ D) y.1).hom ≫
      (B.toFunctor.obj x.1).map (λₗ y.1).hom = 𝟙 _
    rw [B.triangle, ← NatTrans.comp_app, ← Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, NatTrans.id_app]
  · change (B'.toFunctor.map (𝟙 (x.2 ⊙ᵣ d))).app y.2 ≫ (B'.balance x.2 d y.2).hom ≫
      (B'.toFunctor.obj x.2).map (𝟙 (d ⊙ₗ y.2)) = (B'.balance x.2 d y.2).hom
    simp
  · simp

end Quadruples

variable [Preadditive L] [Linear k L] [IsLocallyPresentable.{v} L] {B : BalancedFunctor k D M N R}
  {B' : BalancedFunctor k D' M' N' R'} (hB : B.IsBalancedDeligneKellyProduct)
    (hB' : B'.IsBalancedDeligneKellyProduct)

section Transformations

variable {H H' : R ⥤ R' ⥤ L} (hH₁ : ∀ r, IsCocontinuousLinear k (H.obj r))
  (hH₂ : ∀ r', IsCocontinuousLinear k (H.flip.obj r'))
  (hH'₁ : ∀ r, IsCocontinuousLinear k (H'.obj r))
  (hH'₂ : ∀ r', IsCocontinuousLinear k (H'.flip.obj r'))
include hB hB' hH₁ hH₂ hH'₁ hH'₂

/-- Two transformations that agree on all quadruples are equal. -/
theorem quadTrans_ext {t t' : H ⟶ H'}
    (h : ∀ m n m' n', (t.app ((B.toFunctor.obj m).obj n)).app ((B'.toFunctor.obj m').obj n') =
      (t'.app ((B.toFunctor.obj m).obj n)).app ((B'.toFunctor.obj m').obj n')) : t = t' :=
  BalancedFunctor.IsBalancedDeligneKellyProduct.bifunctorTrans_ext hB hH₂ hH'₂ fun m n r =>
    congr_app (hB'.natTrans_ext (hH₁ _) (hH'₁ _) (h m n)) r

/-- A transformation of the restrictions respecting the balancings is the restriction of one of the
bifunctors. -/
theorem exists_quadTrans (t : quadFunctor B B' H ⟶ quadFunctor B B' H')
    (ht : (quadBalancing B B' H).Commutes (quadBalancing B B' H') fun x y => (t.app x).app y) :
    ∃ τ : H ⟶ H', ∀ (x : M × M') (y : N × N'),
      (τ.app ((B.toFunctor.obj x.1).obj y.1)).app ((B'.toFunctor.obj x.2).obj y.2) =
        (t.app x).app y := by
  have n₁ : ∀ {x x' : M × M'} (f : x ⟶ x') (y : N × N'),
      (Functor.uncurry.obj H).map (((B.toFunctor.map f.1).app y.1,
        (B'.toFunctor.map f.2).app y.2) : ((_, _) : R × R') ⟶ (_, _)) ≫ (t.app x').app y =
        (t.app x).app y ≫ (Functor.uncurry.obj H').map (((B.toFunctor.map f.1).app y.1,
          (B'.toFunctor.map f.2).app y.2) : ((_, _) : R × R') ⟶ (_, _)) :=
    fun f y => congr_app (t.naturality f) y
  have n₂ : ∀ (x : M × M') {y y' : N × N'} (g : y ⟶ y'),
      (Functor.uncurry.obj H).map (((B.toFunctor.obj x.1).map g.1,
        (B'.toFunctor.obj x.2).map g.2) : ((_, _) : R × R') ⟶ (_, _)) ≫ (t.app x).app y' =
        (t.app x).app y ≫ (Functor.uncurry.obj H').map (((B.toFunctor.obj x.1).map g.1,
          (B'.toFunctor.obj x.2).map g.2) : ((_, _) : R × R') ⟶ (_, _)) :=
    fun x _ _ g => (t.app x).naturality g
  have hfst : ∀ (x : M × M') (d : D) (y : N × N'),
      (H.map (B.balance x.1 d y.1).hom).app _ ≫ (t.app x).app (d ⊙ₗ y.1, y.2) =
        (t.app (x.1 ⊙ᵣ d, x.2)).app y ≫ (H'.map (B.balance x.1 d y.1).hom).app _ :=
    fun x d y => by
      have e := Balancing.Commutes.balFst t ht x d y
      rw [quadBalancing_balFst, quadBalancing_balFst] at e
      exact e
  have hsnd : ∀ (x : M × M') (d : D') (y : N × N'),
      (H.obj _).map (B'.balance x.2 d y.2).hom ≫ (t.app x).app (y.1, d ⊙ₗ y.2) =
        (t.app (x.1, x.2 ⊙ᵣ d)).app y ≫ (H'.obj _).map (B'.balance x.2 d y.2).hom :=
    fun x d y => by
      have e := Balancing.Commutes.balSnd t ht x d y
      rw [quadBalancing_balSnd, quadBalancing_balSnd] at e
      exact e
  choose α hα using fun (m : M) (n : N) =>
    hB'.exists_natTrans (hH₁ ((B.toFunctor.obj m).obj n)) (hH'₁ ((B.toFunctor.obj m).obj n))
      (fun m' n' => (t.app ((m, m') : M × M')).app ((n, n') : N × N'))
      (fun {m' m''} f n' => by
        simpa using n₁ (((𝟙 m, f)) : ((m, m') : M × M') ⟶ (m, m'')) ((n, n') : N × N'))
      (fun m' {n' n''} g => by
        simpa using n₂ ((m, m') : M × M') (((𝟙 n, g)) : ((n, n') : N × N') ⟶ (n, n'')))
      (fun m' d n' => hsnd ((m, m') : M × M') d ((n, n') : N × N'))
  obtain ⟨τ, hτ⟩ := BalancedFunctor.IsBalancedDeligneKellyProduct.exists_bifunctorTrans hB hH₂ hH'₂
    (fun m n r => (α m n).app r)
    (fun m n _ _ u => (α m n).naturality u)
    (fun {m m'} f n => congr_app (hB'.natTrans_ext (hH₁ _) (hH'₁ _)
      (α := H.map ((B.toFunctor.map f).app n) ≫ α m' n)
      (β := α m n ≫ H'.map ((B.toFunctor.map f).app n)) fun m₀ n₀ => by
        rw [NatTrans.comp_app, NatTrans.comp_app, hα, hα]
        simpa using n₁ (((f, 𝟙 m₀)) : ((m, m₀) : M × M') ⟶ (m', m₀)) ((n, n₀) : N × N')))
    (fun m {n n'} g => congr_app (hB'.natTrans_ext (hH₁ _) (hH'₁ _)
      (α := H.map ((B.toFunctor.obj m).map g) ≫ α m n')
      (β := α m n ≫ H'.map ((B.toFunctor.obj m).map g)) fun m₀ n₀ => by
        rw [NatTrans.comp_app, NatTrans.comp_app, hα, hα]
        simpa using n₂ ((m, m₀) : M × M') (((g, 𝟙 n₀)) : ((n, n₀) : N × N') ⟶ (n', n₀))))
    (fun m d n => congr_app (hB'.natTrans_ext (hH₁ _) (hH'₁ _)
      (α := H.map (B.balance m d n).hom ≫ α m (d ⊙ₗ n))
      (β := α (m ⊙ᵣ d) n ≫ H'.map (B.balance m d n).hom) fun m₀ n₀ => by
        rw [NatTrans.comp_app, NatTrans.comp_app, hα, hα]
        exact hfst ((m, m₀) : M × M') d ((n, n₀) : N × N')))
  exact ⟨τ, fun x y => (hτ x.1 y.1 _).trans (hα x.1 y.1 x.2 y.2)⟩

end Transformations

section Existence

variable {F : M × M' ⥤ N × N' ⥤ L} (β : Balancing (D × D') F)
  (hF₁ : ∀ (m' : M') (y : N × N'), IsCocontinuousLinear k (Prod.sectL M m' ⋙ F.flip.obj y))
  (hF₂ : ∀ (x : M × M') (n' : N'), IsCocontinuousLinear k (Prod.sectL N n' ⋙ F.obj x))
  (hF₁' : ∀ (m : M) (y : N × N'), IsCocontinuousLinear k (Prod.sectR m M' ⋙ F.flip.obj y))
  (hF₂' : ∀ (x : M × M') (n : N), IsCocontinuousLinear k (Prod.sectR n N' ⋙ F.obj x))
include hB hB' hF₁ hF₂ hF₁' hF₂'

/-- A balanced bifunctor on quadruples, cocontinuous and linear in each of the four objects, is
the restriction of a bifunctor cocontinuous and linear in both variables. -/
theorem exists_quadBifunctor :
    ∃ H : R ⥤ R' ⥤ L, (∀ r, IsCocontinuousLinear k (H.obj r)) ∧
      (∀ r', IsCocontinuousLinear k (H.flip.obj r')) ∧
      ∃ e : quadFunctor B B' H ≅ F,
        (quadBalancing B B' H).Commutes β fun x y => (e.hom.app x).app y := by
  -- balanced functors over `D`, parametrised by the other pair
  let Φ : M' × N' ⥤ CocontinuousBalancedFunctor k D M N L :=
    { obj := fun z =>
       ⟨{ toFunctor := Prod.sectL M z.1 ⋙ F ⋙
            (Functor.whiskeringLeft N (N × N') L).obj (Prod.sectL N z.2)
          rightExactLinear_left := fun m => (hF₂ ((m, z.1) : M × M') z.2).isRightExactLinear k
          rightExactLinear_right := fun n => (hF₁ z.1 ((n, z.2) : N × N')).isRightExactLinear k
          balance := fun m c n => β.balFst ((m, z.1) : M × M') c ((n, z.2) : N × N')
          balance_naturality_left := fun f c n => β.balFst_naturality_left
            ((f, 𝟙 z.1) : ((_, z.1) : M × M') ⟶ (_, z.1)) c ((n, z.2) : N × N')
          balance_naturality_middle := fun m _ _ g n =>
            β.balFst_naturality_middle ((m, z.1) : M × M') g ((n, z.2) : N × N')
          balance_naturality_right := fun m c _ _ h => β.balFst_naturality_right
            ((m, z.1) : M × M') c ((h, 𝟙 z.2) : ((_, z.2) : N × N') ⟶ (_, z.2))
          pentagon := fun m c c' n =>
            β.balFst_pentagon ((m, z.1) : M × M') c c' ((n, z.2) : N × N')
          triangle := fun m n => β.balFst_triangle ((m, z.1) : M × M') ((n, z.2) : N × N') },
        ⟨fun m => hF₂ ((m, z.1) : M × M') z.2, fun n => hF₁ z.1 ((n, z.2) : N × N')⟩⟩
      map := fun {z z'} w => ObjectProperty.homMk
        { toNatTrans :=
            { app := fun m =>
                { app := fun n => (F.map (𝟙 m ×ₘ w.1)).app (n, z.2) ≫
                    (F.obj (m, z'.1)).map (𝟙 n ×ₘ w.2)
                  naturality := fun n n' g => by
                    change (F.obj (m, z.1)).map (g ×ₘ 𝟙 z.2) ≫ (F.map (𝟙 m ×ₘ w.1)).app (n', z.2) ≫
                        (F.obj (m, z'.1)).map (𝟙 n' ×ₘ w.2) =
                      ((F.map (𝟙 m ×ₘ w.1)).app (n, z.2) ≫ (F.obj (m, z'.1)).map (𝟙 n ×ₘ w.2)) ≫
                        (F.obj (m, z'.1)).map (g ×ₘ 𝟙 z'.2)
                    rw [NatTrans.naturality_assoc, Category.assoc, ← Functor.map_comp,
                      ← Functor.map_comp]
                    congr 2
                    ext <;> simp }
              naturality := fun m m' f => NatTrans.ext (funext fun n => by
                change (F.map (f ×ₘ 𝟙 z.1)).app (n, z.2) ≫ (F.map (𝟙 m' ×ₘ w.1)).app (n, z.2) ≫
                    (F.obj (m', z'.1)).map (𝟙 n ×ₘ w.2) =
                  ((F.map (𝟙 m ×ₘ w.1)).app (n, z.2) ≫ (F.obj (m, z'.1)).map (𝟙 n ×ₘ w.2)) ≫
                    (F.map (f ×ₘ 𝟙 z'.1)).app (n, z'.2)
                rw [Category.assoc, NatTrans.naturality, ← NatTrans.comp_app_assoc, ← F.map_comp,
                  ← NatTrans.comp_app_assoc, ← F.map_comp]
                congr 3
                ext <;> simp) }
          comm := fun m c n => by
            have e₁ : (F.map (𝟙 (m ⊙ᵣ c) ×ₘ w.1)).app (n, z.2) ≫
                (β.balFst (m, z'.1) c (n, z.2)).hom =
              (β.balFst (m, z.1) c (n, z.2)).hom ≫
                (F.map (𝟙 m ×ₘ w.1)).app (c ⊙ₗ n, z.2) := by
              have e := β.balFst_naturality_left
                ((𝟙 m, w.1) : ((m, z.1) : M × M') ⟶ (m, z'.1)) c ((n, z.2) : N × N')
              rwa [MonoidalRightAction.id_actionHomLeft] at e
            have e₂ : (F.obj (m ⊙ᵣ c, z'.1)).map (𝟙 n ×ₘ w.2) ≫
                (β.balFst (m, z'.1) c (n, z'.2)).hom =
              (β.balFst (m, z'.1) c (n, z.2)).hom ≫
                (F.obj (m, z'.1)).map (𝟙 (c ⊙ₗ n) ×ₘ w.2) := by
              have e := β.balFst_naturality_right ((m, z'.1) : M × M') c
                ((𝟙 n, w.2) : ((n, z.2) : N × N') ⟶ (n, z'.2))
              rwa [MonoidalLeftAction.actionHomRight_id] at e
            exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e₁.symm).trans
              ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e₂.symm).trans
                (Category.assoc _ _ _).symm)))) }
      map_id := fun z => by
        refine ObjectProperty.hom_ext _ (BalancedFunctor.hom_ext ?_)
        ext m n
        change (F.map (𝟙 (m, z.1))).app (n, z.2) ≫ (F.obj (m, z.1)).map (𝟙 (n, z.2)) = 𝟙 _
        rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, NatTrans.id_app]
        exact Category.comp_id _
      map_comp := fun {z₁ z₂ z₃} v w => by
        refine ObjectProperty.hom_ext _ (BalancedFunctor.hom_ext ?_)
        ext m n
        change (F.map (𝟙 m ×ₘ (v.1 ≫ w.1))).app (n, z₁.2) ≫
            (F.obj (m, z₃.1)).map (𝟙 n ×ₘ (v.2 ≫ w.2)) =
          ((F.map (𝟙 m ×ₘ v.1)).app (n, z₁.2) ≫ (F.obj (m, z₂.1)).map (𝟙 n ×ₘ v.2)) ≫
            (F.map (𝟙 m ×ₘ w.1)).app (n, z₂.2) ≫ (F.obj (m, z₃.1)).map (𝟙 n ×ₘ w.2)
        rw [Category.assoc, NatTrans.naturality_assoc, ← Functor.map_comp,
          ← NatTrans.comp_app_assoc, ← F.map_comp]
        congr 3
        · exact Prod.ext (Category.comp_id _).symm rfl
        · exact (Category.comp_id _).symm }
  let S := hB.liftFamily Φ
  have hS : ∀ z, IsCocontinuousLinear k (S.obj z) := hB.isCocontinuousLinear_liftFamily_obj Φ
  let i : ∀ z m n, (S.obj z).obj ((B.toFunctor.obj m).obj n) ≅
      (F.obj ((m, z.1) : M × M')).obj ((n, z.2) : N × N') := hB.liftFamilyIso Φ
  have hi₁ : ∀ z {m m' : M} (f : m ⟶ m') n, (S.obj z).map ((B.toFunctor.map f).app n) ≫
      (i z m' n).hom = (i z m n).hom ≫
        (F.map (f ×ₘ 𝟙 z.1)).app (n, z.2) :=
    fun z _ _ f n => hB.liftFamilyIso_naturality_left Φ z f n
  have hi₂ : ∀ z m {n n' : N} (g : n ⟶ n'), (S.obj z).map ((B.toFunctor.obj m).map g) ≫
      (i z m n').hom = (i z m n).hom ≫
        (F.obj (m, z.1)).map (g ×ₘ 𝟙 z.2) :=
    fun z m _ _ g => hB.liftFamilyIso_naturality_right Φ z m g
  have hi₃ : ∀ z m c n, (S.obj z).map (B.balance m c n).hom ≫ (i z m (c ⊙ₗ n)).hom =
      (i z (m ⊙ᵣ c) n).hom ≫ (β.balFst ((m, z.1) : M × M') c ((n, z.2) : N × N')).hom :=
    fun z m c n => hB.liftFamilyIso_balance Φ z m c n
  have hi₄ : ∀ {z z' : M' × N'} (w : z ⟶ z') m n,
      (S.map w).app ((B.toFunctor.obj m).obj n) ≫ (i z' m n).hom = (i z m n).hom ≫
        (F.map (𝟙 m ×ₘ w.1)).app (n, z.2) ≫ (F.obj (m, z'.1)).map (𝟙 n ×ₘ w.2) :=
    fun w m n => hB.liftFamilyIso_naturality_param Φ w m n
  have hM : ∀ (m : M) (m' : M') (y : N × N'), (F.map (𝟙 m ×ₘ 𝟙 m')).app y = 𝟙 _ :=
    fun m m' y => congr_app (F.map_id (m, m')) y
  have hN : ∀ (x : M × M') (n : N) (n' : N'), (F.obj x).map (𝟙 n ×ₘ 𝟙 n') = 𝟙 _ :=
    fun x n n' => (F.obj x).map_id (n, n')
  -- the balancing over `D'` on a fixed object of `R`
  choose μ hμ using fun (m' : M') (d : D') (n' : N') => hB.exists_natIso
    (hS ((m' ⊙ᵣ d, n') : M' × N')) (hS ((m', d ⊙ₗ n') : M' × N'))
    (fun m n => (i (m' ⊙ᵣ d, n') m n).hom ≫
      (β.balSnd ((m, m') : M × M') d ((n, n') : N × N')).hom ≫ (i (m', d ⊙ₗ n') m n).inv)
    (fun {m₁ m₂} f n => by
      have e : (F.map (f ×ₘ 𝟙 (m' ⊙ᵣ d))).app (n, n') ≫ (β.balSnd (m₂, m') d (n, n')).hom =
          (β.balSnd (m₁, m') d (n, n')).hom ≫ (F.map (f ×ₘ 𝟙 m')).app (n, d ⊙ₗ n') := by
        have e := β.balSnd_naturality_left (f ×ₘ 𝟙 m') d (n, n')
        simp only [MonoidalRightAction.id_actionHomLeft] at e
        exact e
      simp only [reassoc_of% hi₁, reassoc_of% e, Category.assoc]
      refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
      rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, hi₁])
    (fun m {n₁ n₂} g => by
      have e : (F.obj (m, m' ⊙ᵣ d)).map (g ×ₘ 𝟙 n') ≫ (β.balSnd (m, m') d (n₂, n')).hom =
          (β.balSnd (m, m') d (n₁, n')).hom ≫ (F.obj (m, m')).map (g ×ₘ 𝟙 (d ⊙ₗ n')) := by
        have e := β.balSnd_naturality_right (m, m') d (g ×ₘ 𝟙 n')
        simp only [MonoidalLeftAction.actionHomRight_id] at e
        exact e
      simp only [reassoc_of% hi₂, reassoc_of% e, Category.assoc]
      refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
      rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, hi₂])
    (fun m c n => by
      have e : (β.balFst (m, m' ⊙ᵣ d) c (n, n')).hom ≫ (β.balSnd (m, m') d (c ⊙ₗ n, n')).hom =
          (β.balSnd (m ⊙ᵣ c, m') d (n, n')).hom ≫ (β.balFst (m, m') c (n, d ⊙ₗ n')).hom :=
        (β.balance_eq_fst_snd ((m, m') : M × M') c d ((n, n') : N × N')).symm.trans
          (β.balance_eq_snd_fst ((m, m') : M × M') c d ((n, n') : N × N'))
      simp only [reassoc_of% hi₃, reassoc_of% e, Category.assoc]
      refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
      rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, hi₃])
    (fun m n => inferInstance)
  have μ_app : ∀ m' d n' m n, (μ m' d n').hom.app ((B.toFunctor.obj m).obj n) ≫
      (i _ m n).hom = (i _ m n).hom ≫ (β.balSnd ((m, m') : M × M') d ((n, n') : N × N')).hom :=
    fun m' d n' m n => by simp [hμ]
  have hΨ₁ : ∀ r m', IsCocontinuousLinear k ((Functor.curry.obj (S.flip.obj r)).obj m') :=
    fun r m' =>
    hB.isCocontinuousLinear_liftFamily_flip (Prod.sectR m' N' ⋙ Φ)
      (fun m n => Prod.sectR n N' ⋙ F.obj ((m, m') : M × M'))
      (fun m n => hF₂' ((m, m') : M × M') n) (fun n' m n => i (m', n') m n)
      (fun {n₁ n₂} g m n => by
        refine (hi₄ (𝟙 m' ×ₘ g) m n).trans (congrArg (_ ≫ ·) ?_)
        change (F.map (𝟙 (m, m'))).app (n, n₁) ≫ _ = _
        rw [F.map_id]
        exact Category.id_comp _) r
  have hΨ₂ : ∀ r n', IsCocontinuousLinear k ((Functor.curry.obj (S.flip.obj r)).flip.obj n') :=
    fun r n' =>
    hB.isCocontinuousLinear_liftFamily_flip (Prod.sectL M' n' ⋙ Φ)
      (fun m n => Prod.sectR m M' ⋙ F.flip.obj ((n, n') : N × N'))
      (fun m n => hF₁' m ((n, n') : N × N')) (fun m' m n => i (m', n') m n)
      (fun {m₁ m₂} f m n => by
        refine (hi₄ (f ×ₘ 𝟙 n') m n).trans (congrArg (_ ≫ ·) ?_)
        change _ ≫ (F.obj (m, m₂)).map (𝟙 (n, n')) = _
        rw [CategoryTheory.Functor.map_id]
        exact Category.comp_id _) r
  let Ψ : R ⥤ CocontinuousBalancedFunctor k D' M' N' L :=
    { obj := fun r =>
       ⟨{ toFunctor := Functor.curry.obj (S.flip.obj r)
          rightExactLinear_left := fun m' => (hΨ₁ r m').isRightExactLinear k
          rightExactLinear_right := fun n' => (hΨ₂ r n').isRightExactLinear k
          balance := fun m' d n' => (μ m' d n').app r
          balance_naturality_left := fun {m₁ m₂} f d n' => congr_app
            (hB.natTrans_ext (hS _) (hS _) (F := S.obj (m₁ ⊙ᵣ d, n'))
              (G := S.obj (m₂, d ⊙ₗ n'))
              (α := S.map ((f ⊵ᵣ d, 𝟙 n') : ((m₁ ⊙ᵣ d, n') : M' × N') ⟶ (m₂ ⊙ᵣ d, n')) ≫
                (μ m₂ d n').hom)
              (β := (μ m₁ d n').hom ≫
                S.map ((f, 𝟙 (d ⊙ₗ n')) : ((m₁, d ⊙ₗ n') : M' × N') ⟶ (m₂, d ⊙ₗ n')))
              fun m n => by
                rw [NatTrans.comp_app, NatTrans.comp_app, ← cancel_mono (i _ m n).hom,
                  Category.assoc, Category.assoc, μ_app, reassoc_of% hi₄, hi₄, reassoc_of% μ_app]
                have e : (F.map (𝟙 m ×ₘ f ⊵ᵣ d)).app (n, n') ≫ (β.balSnd (m, m₂) d (n, n')).hom =
                    (β.balSnd (m, m₁) d (n, n')).hom ≫
                      (F.map (𝟙 m ×ₘ f)).app (n, d ⊙ₗ n') :=
                  β.balSnd_naturality_left (𝟙 m ×ₘ f) d (n, n')
                simp only [hN, Category.comp_id, Category.id_comp, e]) r
          balance_naturality_middle := fun m' {d₁ d₂} g n' => congr_app
            (hB.natTrans_ext (hS _) (hS _) (F := S.obj (m' ⊙ᵣ d₁, n'))
              (G := S.obj (m', d₂ ⊙ₗ n'))
              (α := S.map ((m' ⊴ᵣ g, 𝟙 n') : ((m' ⊙ᵣ d₁, n') : M' × N') ⟶ (m' ⊙ᵣ d₂, n')) ≫
                (μ m' d₂ n').hom)
              (β := (μ m' d₁ n').hom ≫
                S.map ((𝟙 m', g ⊵ₗ n') : ((m', d₁ ⊙ₗ n') : M' × N') ⟶ (m', d₂ ⊙ₗ n')))
              fun m n => by
                rw [NatTrans.comp_app, NatTrans.comp_app, ← cancel_mono (i _ m n).hom,
                  Category.assoc, Category.assoc, μ_app, reassoc_of% hi₄, hi₄, reassoc_of% μ_app]
                have e : (F.map (𝟙 m ×ₘ m' ⊴ᵣ g)).app (n, n') ≫
                    (β.balSnd (m, m') d₂ (n, n')).hom = (β.balSnd (m, m') d₁ (n, n')).hom ≫
                      (F.obj (m, m')).map (𝟙 n ×ₘ g ⊵ₗ n') :=
                  β.balSnd_naturality_middle (m, m') g (n, n')
                simp only [hM, hN, Category.id_comp, e]) r
          balance_naturality_right := fun m' d {n₁ n₂} g => congr_app
            (hB.natTrans_ext (hS _) (hS _) (F := S.obj (m' ⊙ᵣ d, n₁))
              (G := S.obj (m', d ⊙ₗ n₂))
              (α := S.map ((𝟙 (m' ⊙ᵣ d), g) : ((m' ⊙ᵣ d, n₁) : M' × N') ⟶ (m' ⊙ᵣ d, n₂)) ≫
                (μ m' d n₂).hom)
              (β := (μ m' d n₁).hom ≫
                S.map ((𝟙 m', d ⊴ₗ g) : ((m', d ⊙ₗ n₁) : M' × N') ⟶ (m', d ⊙ₗ n₂)))
              fun m n => by
                rw [NatTrans.comp_app, NatTrans.comp_app, ← cancel_mono (i _ m n).hom,
                  Category.assoc, Category.assoc, μ_app, reassoc_of% hi₄, hi₄, reassoc_of% μ_app]
                have e : (F.obj (m, m' ⊙ᵣ d)).map (𝟙 n ×ₘ g) ≫
                    (β.balSnd (m, m') d (n, n₂)).hom = (β.balSnd (m, m') d (n, n₁)).hom ≫
                      (F.obj (m, m')).map (𝟙 n ×ₘ d ⊴ₗ g) :=
                  β.balSnd_naturality_right (m, m') d (𝟙 n ×ₘ g)
                simp only [hM, Category.id_comp, e]) r
          pentagon := fun m' d d' n' => congr_app
            (hB.natTrans_ext (hS _) (hS _) (F := S.obj (m' ⊙ᵣ (d ⊗ d'), n'))
              (G := S.obj (m', d ⊙ₗ d' ⊙ₗ n'))
              (α := (μ m' (d ⊗ d') n').hom ≫ S.map ((𝟙 m', (αₗ d d' n').hom) :
                ((m', (d ⊗ d') ⊙ₗ n') : M' × N') ⟶ (m', d ⊙ₗ d' ⊙ₗ n')))
              (β := S.map (((αᵣ m' d d').hom, 𝟙 n') :
                ((m' ⊙ᵣ (d ⊗ d'), n') : M' × N') ⟶ ((m' ⊙ᵣ d) ⊙ᵣ d', n')) ≫
                  (μ (m' ⊙ᵣ d) d' n').hom ≫ (μ m' d (d' ⊙ₗ n')).hom)
              fun m n => by
                simp only [NatTrans.comp_app]
                rw [← cancel_mono (i _ m n).hom]
                simp only [Category.assoc]
                rw [hi₄, reassoc_of% μ_app, μ_app, reassoc_of% μ_app, reassoc_of% hi₄]
                have e : (β.balSnd (m, m') (d ⊗ d') (n, n')).hom ≫
                      (F.obj (m, m')).map (𝟙 n ×ₘ (αₗ d d' n').hom) =
                    (F.map (𝟙 m ×ₘ (αᵣ m' d d').hom)).app (n, n') ≫
                      (β.balSnd (m, m' ⊙ᵣ d) d' (n, n')).hom ≫
                        (β.balSnd (m, m') d (n, d' ⊙ₗ n')).hom :=
                  β.balSnd_pentagon (m, m') d d' (n, n')
                simp only [hM, hN, Category.id_comp, e]) r
          triangle := fun m' n' => congr_app
            (hB.natTrans_ext (hS _) (hS _) (F := S.obj (m' ⊙ᵣ 𝟙_ D', n')) (G := S.obj (m', n'))
              (α := (μ m' (𝟙_ D') n').hom ≫ S.map ((𝟙 m', (λₗ n').hom) :
                ((m', 𝟙_ D' ⊙ₗ n') : M' × N') ⟶ (m', n')))
              (β := S.map (((ρᵣ m').hom, 𝟙 n') : ((m' ⊙ᵣ 𝟙_ D', n') : M' × N') ⟶ (m', n')))
              fun m n => by
                simp only [NatTrans.comp_app]
                rw [← cancel_mono (i _ m n).hom]
                simp only [Category.assoc]
                rw [hi₄, reassoc_of% μ_app, hi₄]
                have e : (β.balSnd (m, m') (𝟙_ D') (n, n')).hom ≫
                      (F.obj (m, m')).map (𝟙 n ×ₘ (λₗ n').hom) =
                    (F.map (𝟙 m ×ₘ (ρᵣ m').hom)).app (n, n') :=
                  β.balSnd_triangle (m, m') (n, n')
                simp only [hM, hN, Category.comp_id, Category.id_comp, e]) r },
        ⟨hΨ₁ r, hΨ₂ r⟩⟩
      map := fun {r₁ r₂} u => ObjectProperty.homMk
        { toNatTrans :=
            { app := fun m' =>
                { app := fun n' => (S.obj (m', n')).map u
                  naturality := fun n₁ n₂ g => ((S.map
                    ((𝟙 m', g) : ((m', n₁) : M' × N') ⟶ (m', n₂))).naturality u).symm }
              naturality := fun m₁ m₂ f => NatTrans.ext (funext fun n' => ((S.map
                ((f, 𝟙 n') : ((m₁, n') : M' × N') ⟶ (m₂, n'))).naturality u).symm) }
          comm := fun m' d n' => ((μ m' d n').hom.naturality u).symm }
      map_id := fun r => by
        refine ObjectProperty.hom_ext _ (BalancedFunctor.hom_ext ?_)
        ext m' n'
        exact (S.obj (m', n')).map_id r
      map_comp := fun u v => by
        refine ObjectProperty.hom_ext _ (BalancedFunctor.hom_ext ?_)
        ext m' n'
        exact (S.obj (m', n')).map_comp u v }
  let H := hB'.liftFamily Ψ
  let i' : ∀ r m' n', (H.obj r).obj ((B'.toFunctor.obj m').obj n') ≅ (S.obj (m', n')).obj r :=
    hB'.liftFamilyIso Ψ
  have hi'₄ : ∀ {r r'} (u : r ⟶ r') m' n',
      (H.map u).app ((B'.toFunctor.obj m').obj n') ≫ (i' r' m' n').hom =
        (i' r m' n').hom ≫ (S.obj (m', n')).map u :=
    fun u m' n' => hB'.liftFamilyIso_naturality_param Ψ u m' n'
  have hi'₁ : ∀ r {m₁ m₂ : M'} (f : m₁ ⟶ m₂) n',
      (H.obj r).map ((B'.toFunctor.map f).app n') ≫ (i' r m₂ n').hom = (i' r m₁ n').hom ≫
        (S.map ((f, 𝟙 n') : ((m₁, n') : M' × N') ⟶ (m₂, n'))).app r :=
    fun r _ _ f n' => hB'.liftFamilyIso_naturality_left Ψ r f n'
  have hi'₂ : ∀ r m' {n₁ n₂ : N'} (g : n₁ ⟶ n₂),
      (H.obj r).map ((B'.toFunctor.obj m').map g) ≫ (i' r m' n₂).hom = (i' r m' n₁).hom ≫
        (S.map ((𝟙 m', g) : ((m', n₁) : M' × N') ⟶ (m', n₂))).app r :=
    fun r m' _ _ g => hB'.liftFamilyIso_naturality_right Ψ r m' g
  have hi'₃ : ∀ r m' d n', (H.obj r).map (B'.balance m' d n').hom ≫ (i' r m' (d ⊙ₗ n')).hom =
      (i' r (m' ⊙ᵣ d) n').hom ≫ (μ m' d n').hom.app r :=
    fun r m' d n' => hB'.liftFamilyIso_balance Ψ r m' d n'
  refine ⟨H, hB'.isCocontinuousLinear_liftFamily_obj Ψ,
    fun r' => hB'.isCocontinuousLinear_liftFamily_flip Ψ (fun m' n' => S.obj (m', n'))
      (fun _ _ => hS _) i' hi'₄ r', ?_⟩
  let j : ∀ (x : M × M') (y : N × N'), ((quadFunctor B B' H).obj x).obj y ≅ (F.obj x).obj y :=
    fun x y => i' ((B.toFunctor.obj x.1).obj y.1) x.2 y.2 ≪≫ i (x.2, y.2) x.1 y.1
  refine ⟨NatIso.ofComponents (fun x => NatIso.ofComponents (j x) fun {y y'} g => ?_)
    (fun {x x'} f => NatTrans.ext (funext fun y => ?_)),
    Balancing.commutes_of_balFst_balSnd _ (fun x d y => ?_) (fun x d y => ?_)⟩
  · change ((H.map ((B.toFunctor.obj x.1).map g.1)).app ((B'.toFunctor.obj x.2).obj y.2) ≫
        (H.obj _).map ((B'.toFunctor.obj x.2).map g.2)) ≫ (i' _ _ _).hom ≫ (i _ _ _).hom =
      ((i' _ _ _).hom ≫ (i _ _ _).hom) ≫ (F.obj x).map g
    simp only [Category.assoc]
    rw [reassoc_of% hi'₂, reassoc_of% hi'₄, NatTrans.naturality_assoc, hi₂, reassoc_of% hi₄]
    congr 2
    simp only [hM, Category.id_comp, ← Functor.map_comp]
    refine congrArg (F.obj x).map (Prod.ext ?_ ?_) <;> simp
  · change ((H.map ((B.toFunctor.map f.1).app y.1)).app ((B'.toFunctor.obj x.2).obj y.2) ≫
        (H.obj _).map ((B'.toFunctor.map f.2).app y.2)) ≫ (i' _ _ _).hom ≫ (i _ _ _).hom =
      ((i' _ _ _).hom ≫ (i _ _ _).hom) ≫ (F.map f).app y
    simp only [Category.assoc]
    rw [reassoc_of% hi'₁, reassoc_of% hi'₄, NatTrans.naturality_assoc, hi₁, reassoc_of% hi₄]
    congr 2
    simp only [hN, Category.id_comp, ← NatTrans.comp_app, ← F.map_comp]
    refine congrArg (fun t => (F.map t).app y) (Prod.ext ?_ ?_) <;> simp
  · change _ ≫ (i' _ _ _).hom ≫ (i _ _ _).hom = ((i' _ _ _).hom ≫ (i _ _ _).hom) ≫ _
    rw [quadBalancing_balFst, reassoc_of% hi'₄, hi₃, Category.assoc]
  · change _ ≫ (i' _ _ _).hom ≫ (i _ _ _).hom = ((i' _ _ _).hom ≫ (i _ _ _).hom) ≫ _
    rw [quadBalancing_balSnd, reassoc_of% hi'₃, μ_app, Category.assoc]

end Existence

end BraidedDualizability.TensModel
