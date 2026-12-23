import Canon.PrTensor.Presentation.Proofs.Model4.Descent.Square.Existence
import Canon.PrTensor.Presentation.Proofs.Model4.Descent.Square.Slide
import Canon.PrTensor.Presentation.Proofs.Model4.Descent.Square.ToMatch

/-!
# Existence of matches

In four boxes of a plane meeting at a corner, whose two short composites along `Q` and whose
middle composite along `Q` are relative products, every balanced functor on the composites along
`P` matches a balanced functor on the composites along `Q`.

## Main results

* `BraidedDualizability.BrTensModel.Plane.exists_match`: existence of matches.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open Canon
open scoped CategoryTheory.Prod

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

namespace Plane

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q] {A : Plane k P Q}

attribute [local instance] Collage.monoidal Collage.leftAction Collage.rightAction
  CollageProduct.pairsMonoidal Canon.prodLeftAction Canon.prodRightAction

variable {i j l : P} {h : i ≤ j} {h' : j ≤ l} {p q r : Q} {g : p ≤ q} {g' : q ≤ r}
  {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]
  {K : A.RowsFunctor h h' g g' L} (S : A.SquareLift h h' g g' K)

namespace SquareLift

/-- The components on pairs of the balancing read across the square are the comparisons on pure
cells. -/
theorem slide_eq_middleComponent
    (x : A.Cell i j h p q g × A.Cell i j h q r g')
    (c : A.Cell j j le_rfl p q g × A.Cell j j le_rfl q r g')
    (y : A.Cell j l h' p q g × A.Cell j l h' q r g') :
    ((S.H.map ((A.vprod g g').baseActions h h' |>.right x c).hom).app _ ≫
        (S.acrossBalancing.balance x c y).hom ≫
        (S.H.obj _).map ((A.vprod g g').baseActions h h' |>.left c y).inv) =
      (S.slide x.1 c.1 y.1 x.2 c.2 y.2).hom := by
  erw [pureBalance_hom, Transpose.bimap_id_right, Transpose.bimap_id_left]
  refine congrArg (fun v ↦ _ ≫ v) ((Category.assoc _ _ _).trans ?_)
  exact congrArg (fun v ↦ _ ≫ v) (Category.assoc _ _ _)

variable [IsLocallyPresentable.{u} L]

/-- For a fixed pure middle cell the comparisons on pure cells extend to the bifunctor. -/
theorem exists_slide_natIso (hcol : ((A.col i j h).balanced g g').IsBalancedDeligneKellyProduct)
    (hcol' : ((A.col j l h').balanced g g').IsBalancedDeligneKellyProduct)
    (s : A.Cell j j le_rfl p q g) (t : A.Cell j j le_rfl q r g') :
    ∃ ν : ((A.row p r (g.trans g')).comp h le_rfl).flip.obj (A.vmul g g' le_rfl s t) ⋙ S.H ≅
        S.H ⋙ (Functor.whiskeringLeft _ _ L).obj
          (((A.row p r (g.trans g')).comp le_rfl h').obj (A.vmul g g' le_rfl s t)),
      ∀ x x' y y', (ν.hom.app (A.vmul g g' h x y)).app (A.vmul g g' h' x' y') =
        (S.slide x s x' y t y').hom := by
  let R := A.row p r (g.trans g')
  let d := A.vmul g g' le_rfl s t
  let Λ := (R.comp h le_rfl).flip.obj d ⋙ S.H
  let Θ := S.H ⋙ (Functor.whiskeringLeft _ _ L).obj ((R.comp le_rfl h').obj d)
  let B := (A.col i j h).balanced g g'
  let B' := (A.col j l h').balanced g g'
  let τ : quadFunctor B B' Λ ≅ quadFunctor B B' Θ :=
    NatIso.ofComponents
      (fun x ↦ NatIso.ofComponents (fun y ↦ S.slide x.1 s x.2 y.1 t y.2)
        fun {y y'} f ↦ by
          have e := S.slide_naturality (𝟙 x.1) (𝟙 s) (𝟙 x.2) f.1 (𝟙 t) f.2
          rw [CollageProduct.map_id] at e
          simp only [Collage.mulHom_id_left, Collage.mulHom_id_right] at e
          dsimp only [CollageProduct.map] at e
          erw [Transpose.bimap_id_left, Transpose.bimap_id_left] at e
          exact e)
      fun {x x'} f ↦ NatTrans.ext (funext fun y ↦ by
        have e := S.slide_naturality f.1 (𝟙 s) f.2 (𝟙 y.1) (𝟙 t) (𝟙 y.2)
        rw [CollageProduct.map_id] at e
        simp only [Collage.mulHom_id_left, Collage.mulHom_id_right] at e
        dsimp only [CollageProduct.map] at e
        erw [Transpose.bimap_id_right, Transpose.bimap_id_right] at e
        exact e)
  have hτ : (quadBalancing B B' Λ).Commutes (quadBalancing B B' Θ)
      fun x y ↦ (τ.hom.app x).app y := fun x c y ↦ by
    have el := S.slide_vassoc_left x.1 c.1 y.1 s t (A.vmul g le_rfl h' x.2 c.2) y.2
    have er := S.slide_vassoc_right x.1 (A.vmul le_rfl g' h c.1 y.1) s t x.2 c.2 y.2
    simp only [Collage.mulHom_id_left, Collage.mulHom_id_right, Transpose.bimap_id_left,
      Transpose.bimap_id_right] at el er
    refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) er).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) el).trans (Category.assoc _ _ _)))))
  have hl := S.bilinear.cocontinuousLinear_left
  have hr := S.bilinear.cocontinuousLinear_right
  have hΛ₁ : ∀ z, IsCocontinuousLinear k (Λ.obj z) := fun z ↦ hl _
  have hΛ₂ : ∀ w, IsCocontinuousLinear k (Λ.flip.obj w) :=
    fun w ↦ (R.cocontinuous_right h le_rfl d).comp (hr w)
  have hΘ₁ : ∀ z, IsCocontinuousLinear k (Θ.obj z) :=
    fun z ↦ (R.cocontinuous_left le_rfl h' d).comp (hl z)
  have hΘ₂ : ∀ w, IsCocontinuousLinear k (Θ.flip.obj w) := fun w ↦ hr _
  obtain ⟨α, hα⟩ := exists_quadTrans hcol hcol' hΛ₁ hΛ₂ hΘ₁ hΘ₂ τ.hom hτ
  obtain ⟨α', hα'⟩ := exists_quadTrans hcol hcol' hΘ₁ hΘ₂ hΛ₁ hΛ₂ τ.inv (commutes_inv hτ)
  refine ⟨⟨α, α', quadTrans_ext hcol hcol' hΛ₁ hΛ₂ hΛ₁ hΛ₂ fun m n m' n' ↦ ?_,
    quadTrans_ext hcol hcol' hΘ₁ hΘ₂ hΘ₁ hΘ₂ fun m n m' n' ↦ ?_⟩,
    fun x x' y y' ↦ hα (x, x') (y, y')⟩
  · exact ((congrArg (· ≫ _) (hα (m, m') (n, n'))).trans
      (congrArg (_ ≫ ·) (hα' (m, m') (n, n')))).trans (Iso.hom_inv_id_app_app τ _ _)
  · exact ((congrArg (· ≫ _) (hα' (m, m') (n, n'))).trans
      (congrArg (_ ≫ ·) (hα (m, m') (n, n')))).trans (Iso.inv_hom_id_app_app τ _ _)

omit [IsLocallyPresentable.{u} L] in
/-- The comparisons on pure cells commute with the balancing of the middle product. -/
theorem slide_middle (x : A.Cell i j h p q g) (y : A.Cell i j h q r g')
    (s : A.Cell j j le_rfl p q g) (c : A.Cell j j le_rfl q q le_rfl)
    (t : A.Cell j j le_rfl q r g') (x' : A.Cell j l h' p q g) (y' : A.Cell j l h' q r g') :
    (S.H.map ((A.row p r (g.trans g')).mulLeft h le_rfl (A.vmul g g' h x y)
          (A.vassoc g le_rfl g' le_rfl s c t).hom)).app (A.vmul g g' h' x' y') ≫
        (S.slide x s x' y (A.vmul le_rfl g' le_rfl c t) y').hom =
      (S.slide x (A.vmul g le_rfl le_rfl s c) x' y t y').hom ≫
        (S.H.obj (A.vmul g g' h x y)).map ((A.row p r (g.trans g')).mulRight le_rfl h'
          (A.vassoc g le_rfl g' le_rfl s c t).hom (A.vmul g g' h' x' y')) := by
  have e := S.slide_vassoc_middle x y s c t x' y'
  simp only [Collage.mulHom_id_left, Collage.mulHom_id_right, Transpose.bimap_id_left,
    Transpose.bimap_id_right] at e
  exact e

end SquareLift

variable [IsLocallyPresentable.{u} L]

variable (A) in
/-- Every balanced functor on the composites along `P` that is cocontinuous linear in each
variable matches one on the composites along `Q`. -/
theorem exists_match (hcol : ((A.col i j h).balanced g g').IsBalancedDeligneKellyProduct)
    (hcol' : ((A.col j l h').balanced g g').IsBalancedDeligneKellyProduct)
    (hmid : ((A.col j j le_rfl).balanced g g').IsBalancedDeligneKellyProduct)
    (K : A.RowsFunctor h h' g g' L) (hK : IsCocontinuousBilinear k K.toFunctor) :
    ∃ H : A.ColsFunctor h h' g g' L, IsCocontinuousBilinear k H.toFunctor ∧
      Nonempty (A.Match h h' g g' K H) := by
  obtain ⟨S⟩ := A.exists_squareLift h h' g g' hcol hcol' K hK
  let R := A.row p r (g.trans g')
  let : MonoidalRightAction ((A.col j j le_rfl).Cell q q le_rfl)
      ((A.row p q g).Cell j j le_rfl) := (A.col j j le_rfl).rightAction p q g
  let : MonoidalLeftAction ((A.col j j le_rfl).Cell q q le_rfl)
      ((A.row q r g').Cell j j le_rfl) := (A.col j j le_rfl).leftAction q r g'
  let B₀ : BalancedFunctor k ((A.col j j le_rfl).Cell q q le_rfl)
      ((A.row p q g).Cell j j le_rfl) ((A.row q r g').Cell j j le_rfl) (R.Cell j j le_rfl) :=
    (A.col j j le_rfl).balanced g g'
  let : (Functor.uncurry.obj B₀.toFunctor).Monoidal := (A.vprod g g').pairsMonoidal j
  have hp : IsSeparating k ((A.vprod g g').pairs i j h) := isSeparating_pairs hcol
  have hp' : IsSeparating k ((A.vprod g g').pairs j l h') := isSeparating_pairs hcol'
  obtain ⟨G, hG, φ, hφ⟩ := exists_balancedFunctor_of_middle (B := B₀)
    ((A.vprod g g').baseActions h h') hmid
    hp hp'
    (fun c ↦ R.cocontinuous_right h le_rfl c) (fun X ↦ R.cocontinuous_left h le_rfl X)
    (fun c ↦ R.cocontinuous_left le_rfl h' c) (fun W ↦ R.cocontinuous_right le_rfl h' W)
    (fun c ↦ R.cocontinuous_left le_rfl le_rfl c) (fun c ↦ R.cocontinuous_right le_rfl le_rfl c)
    S.bilinear S.acrossBalancing
    (fun c ↦ by
      obtain ⟨ν, hν⟩ := S.exists_slide_natIso hcol hcol' c.1 c.2
      exact ⟨ν, fun x y ↦ (hν x.1 y.1 x.2 y.2).trans (S.slide_eq_middleComponent x c y).symm⟩)
    (fun x s c t y ↦ by
      have e₁ := S.slide_eq_middleComponent x (s, A.vmul le_rfl g' le_rfl c t) y
      have e₂ := S.slide_eq_middleComponent x (A.vmul g le_rfl le_rfl s c, t) y
      have e := S.slide_middle x.1 x.2 s c t y.1 y.2
      rw [← e₁, ← e₂] at e
      exact e)
  exact ⟨G, hG, ⟨S.toMatch G φ hφ⟩⟩

end Plane

end BraidedDualizability.BrTensModel

end
