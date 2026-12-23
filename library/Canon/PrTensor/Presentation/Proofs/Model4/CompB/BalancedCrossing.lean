import Canon.PrTensor.Presentation.Proofs.Model.BalancedCode
import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.CodedCrossing

/-!
# Crossings carried by balanced functors

A balanced functor carries crossings of its two sources to one of its target if the latter is, on
the values of the functor, the first crossing, the balancing and the second crossing. This is kept
when the acting categories are restricted along monoidal functors, when the sources are pulled
back and when the target is pushed forward, so it passes to codes.

## Main definitions

* `BraidedDualizability.BrTensModel.BalancedCrossing`: a balanced functor carries crossings.

## Main results

* `BraidedDualizability.BrTensModel.BalancedCrossing.coded`: coded balanced functors carry coded
  crossings.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.LaxRightLinear
open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u v u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈ u₉

variable {k : Type u} [CommRing k]
  {C : Type u₁} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category.{v} E] [MonoidalCategory E] [Preadditive E] [Linear k E]
  {M : Type u₄} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory k C D M]
  {N : Type u₅} [Category.{v} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction D N] [MonoidalRightAction E N] [BimoduleCategory k D E N]
  {P : Type u₆} [Category.{v} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction C P] [MonoidalRightAction E P] [BimoduleCategory k C E P]

/-- A balanced functor carries the crossings `η` of `c`, `d` and `η'` of `d`, `e` to `θ`: on a
value of the functor `θ` is the first crossing, the balancing and the second crossing. -/
def BalancedCrossing (T : BimoduleBalancedFunctor k C D E M N P) {c : C} {d : D} {e : E}
    (η : ∀ m : M, c ⊙ₗ m ⟶ m ⊙ᵣ d) (η' : ∀ n : N, d ⊙ₗ n ⟶ n ⊙ᵣ e)
    (θ : ∀ x : P, c ⊙ₗ x ⟶ x ⊙ᵣ e) : Prop :=
  ∀ (m : M) (n : N), θ ((T.toFunctor.obj m).obj n) ≫ (T.rightIso m n e).hom =
    (T.leftIso c m n).hom ≫ (T.toFunctor.map (η m)).app n ≫
      (T.balance m d n).hom ≫ (T.toFunctor.obj m).map (η' n)

variable {c : C} {d : D} {e : E}

/-- Following by a bimodule functor keeps carried crossings. -/
theorem BalancedCrossing.postcomp {T : BimoduleBalancedFunctor k C D E M N P}
    {η : ∀ m : M, c ⊙ₗ m ⟶ m ⊙ᵣ d} {η' : ∀ n : N, d ⊙ₗ n ⟶ n ⊙ᵣ e}
    {θ : ∀ x : P, c ⊙ₗ x ⟶ x ⊙ᵣ e} {Q : Type u₇} [Category.{v} Q] [Preadditive Q] [Linear k Q]
    [MonoidalLeftAction C Q] [MonoidalRightAction E Q] [BimoduleCategory k C E Q]
    {S : BimoduleFunctor k C E P Q} {θ' : ∀ x : Q, c ⊙ₗ x ⟶ x ⊙ᵣ e}
    (h : BalancedCrossing T η η' θ) (hS : CarriesCrossing S θ θ') :
    BalancedCrossing (T.postcomp S) η η' θ' := fun m n ↦ by
  change θ' _ ≫ μᵣ S.toFunctor _ e ≫ S.toFunctor.map (T.rightIso m n e).hom =
    (μₗ S.toFunctor c _ ≫ S.toFunctor.map (T.leftIso c m n).hom) ≫
      S.toFunctor.map ((T.toFunctor.map (η m)).app n) ≫
        S.toFunctor.map (T.balance m d n).hom ≫ S.toFunctor.map ((T.toFunctor.obj m).map (η' n))
  rw [← reassoc_of% (hS _), ← Functor.map_comp, h m n]
  simp

variable {M' : Type u₇} [Category.{v} M'] [Preadditive M'] [Linear k M']
  [MonoidalLeftAction C M'] [MonoidalRightAction D M'] [BimoduleCategory k C D M']
  {N' : Type u₈} [Category.{v} N'] [Preadditive N'] [Linear k N']
  [MonoidalLeftAction D N'] [MonoidalRightAction E N'] [BimoduleCategory k D E N']

/-- Pulling the two sources back keeps carried crossings. -/
theorem BalancedCrossing.pullback {T : BimoduleBalancedFunctor k C D E M' N' P}
    {η : ∀ m : M, c ⊙ₗ m ⟶ m ⊙ᵣ d} {η₁ : ∀ m : M', c ⊙ₗ m ⟶ m ⊙ᵣ d}
    {ζ : ∀ n : N, d ⊙ₗ n ⟶ n ⊙ᵣ e} {ζ₁ : ∀ n : N', d ⊙ₗ n ⟶ n ⊙ᵣ e}
    {θ : ∀ x : P, c ⊙ₗ x ⟶ x ⊙ᵣ e} (h : BalancedCrossing T η₁ ζ₁ θ)
    {F : BimoduleFunctor k C D M M'} (hF : CarriesCrossing F η η₁)
    {G : BimoduleFunctor k D E N N'} (hG : CarriesCrossing G ζ ζ₁) :
    BalancedCrossing (T.pullback F G) η ζ θ := by
  intro m n
  change θ _ ≫ (T.rightIso _ _ _).hom ≫ (T.toFunctor.obj _).map (μᵣ G.toFunctor n e) =
    ((T.leftIso _ _ _).hom ≫ (T.toFunctor.map (μₗ F.toFunctor c m)).app _) ≫
      (T.toFunctor.map (F.toFunctor.map (η m))).app _ ≫
        ((T.toFunctor.map (Functor.OplaxRightLinear.δᵣ F.toFunctor m d)).app _ ≫
          (T.balance _ _ _).hom ≫ (T.toFunctor.obj _).map (μₗ G.toFunctor d n)) ≫
        (T.toFunctor.obj _).map (G.toFunctor.map (ζ n))
  rw [reassoc_of% (h (F.toFunctor.obj m) (G.toFunctor.obj n))]
  simp only [Category.assoc, ← NatTrans.comp_app_assoc, ← Functor.map_comp]
  rw [reassoc_of% (hF m), hG n]
  simp

variable {C₀ : Type u₉} [Category.{v} C₀] [MonoidalCategory C₀] [Preadditive C₀] [Linear k C₀]
  {D₀ : Type u₇} [Category.{v} D₀] [MonoidalCategory D₀] [Preadditive D₀] [Linear k D₀]
  {E₀ : Type u₈} [Category.{v} E₀] [MonoidalCategory E₀] [Preadditive E₀] [Linear k E₀]

/-- Restricting the acting categories along monoidal functors keeps carried crossings, read at
objects identified with the given ones. -/
theorem BalancedCrossing.restrict {T : BimoduleBalancedFunctor k C D E M N P}
    {η : ∀ m : M, c ⊙ₗ m ⟶ m ⊙ᵣ d} {η' : ∀ n : N, d ⊙ₗ n ⟶ n ⊙ᵣ e}
    {θ : ∀ x : P, c ⊙ₗ x ⟶ x ⊙ᵣ e} (h : BalancedCrossing T η η' θ)
    (J : C₀ ⥤ C) [J.Monoidal] (K : D₀ ⥤ D) [K.Monoidal] (L : E₀ ⥤ E) [L.Monoidal]
    (hJ : IsRightExactLinear k J) (hK : IsRightExactLinear k K) (hL : IsRightExactLinear k L)
    {c' : C₀} {d' : D₀} {e' : E₀} (i : J.obj c' ≅ c) (j : K.obj d' ≅ d) (l : L.obj e' ≅ e) :
    letI := restrictLeftAction J M
    letI := restrictRightAction K M
    letI := restrictLeftAction K N
    letI := restrictRightAction L N
    letI := restrictLeftAction J P
    letI := restrictRightAction L P
    letI := BimoduleCategory.restrict (M := M) J K hJ hK
    letI := BimoduleCategory.restrict (M := N) K L hK hL
    letI := BimoduleCategory.restrict (M := P) J L hJ hL
    BalancedCrossing (T.restrict J K L hJ hK hL) (c := c') (d := d') (e := e')
      (fun m ↦ (i.hom ⊵ₗ m ≫ η m ≫ m ⊴ᵣ j.inv : J.obj c' ⊙ₗ m ⟶ m ⊙ᵣ K.obj d'))
      (fun n ↦ (j.hom ⊵ₗ n ≫ η' n ≫ n ⊴ᵣ l.inv : K.obj d' ⊙ₗ n ⟶ n ⊙ᵣ L.obj e'))
      (fun x ↦ (i.hom ⊵ₗ x ≫ θ x ≫ x ⊴ᵣ l.inv : J.obj c' ⊙ₗ x ⟶ x ⊙ᵣ L.obj e')) := by
  intro m n
  change (i.hom ⊵ₗ _ ≫ θ _ ≫ _ ⊴ᵣ l.inv) ≫ (T.rightIso m n (L.obj e')).hom =
    (T.leftIso (J.obj c') m n).hom ≫
      (T.toFunctor.map (i.hom ⊵ₗ m ≫ η m ≫ m ⊴ᵣ j.inv)).app n ≫
        (T.balance m (K.obj d') n).hom ≫
          (T.toFunctor.obj m).map (j.hom ⊵ₗ n ≫ η' n ≫ n ⊴ᵣ l.inv)
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
  rw [T.rightIso_naturality_right, reassoc_of% (h m n),
    reassoc_of% (T.leftIso_naturality_left i.hom m n),
    ← reassoc_of% (T.balance_naturality_middle m j.hom n)]
  simp [← NatTrans.comp_app_assoc, ← Functor.map_comp,
    ← MonoidalRightAction.actionHomRight_comp]

section Coded

variable {k : Type u} [Field k] {C D E : Canon.TensorCat.{u, u, u + 1} k}
  {M : Canon.TensorCatBimodule C D} {N : Canon.TensorCatBimodule D E}
  {R : Canon.TensorCatBimodule C E}
  {B : Canon.BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M.carrier N.carrier
    R.carrier}
  {c : C.carrier} {d : D.carrier} {e : E.carrier}
  {c' : (TensorCat.code C).Obj} {d' : (TensorCat.code D).Obj} {e' : (TensorCat.code E).Obj}
  {η : ∀ m : M.carrier, c ⊙ₗ m ≅ m ⊙ᵣ d} {η' : ∀ n : N.carrier, d ⊙ₗ n ≅ n ⊙ᵣ e}
  {θ : ∀ x : R.carrier, c ⊙ₗ x ≅ x ⊙ᵣ e}

/-- A coded balanced functor carries the coded crossings if the functor carries the crossings. -/
theorem BalancedCrossing.coded
    (h : BalancedCrossing B (fun m ↦ (η m).hom) (fun n ↦ (η' n).hom) fun x ↦ (θ x).hom)
    (i : (TensorCat.decode C).obj c' ≅ c) (j : (TensorCat.decode D).obj d' ≅ d)
    (l : (TensorCat.decode E).obj e' ≅ e)
    (nat : ∀ {x x' : R.carrier} (g : x ⟶ x'), c ⊴ₗ g ≫ (θ x').hom = (θ x).hom ≫ g ⊵ᵣ e) :
    BalancedCrossing (TensModel.BimoduleBalancedFunctor.coded B) (c := c') (d := d') (e := e')
      (fun n ↦ (codedCrossing M i j η n).hom) (fun n ↦ (codedCrossing N j l η' n).hom)
      fun n ↦ (codedCrossing R i l θ n).hom :=
  BalancedCrossing.postcomp
    (BalancedCrossing.pullback
      (h.restrict (TensorCat.decode C) (TensorCat.decode D) (TensorCat.decode E)
        ((TensorCat.isCocontinuousLinear_decode C).isRightExactLinear k)
        ((TensorCat.isCocontinuousLinear_decode D).isRightExactLinear k)
        ((TensorCat.isCocontinuousLinear_decode E).isRightExactLinear k) i j l)
      (carriesCrossing_decode i j η) (carriesCrossing_decode j l η'))
    (carriesCrossing_encode i l nat)

end Coded

end BraidedDualizability.BrTensModel

end
