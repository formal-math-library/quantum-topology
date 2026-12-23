import Canon.RepresentationTheory.GeometricLanglands.LocalGlobal
import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat
import Mathlib.CategoryTheory.Category.GaloisConnection
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

universe u

open CategoryTheory
open scoped Bicategory

noncomputable section

namespace AlgebraicGeometry.RanSpace.LocalGlobalSanity

section Abstract

variable {B : Type*} [Bicategory B] {ι : Type*} {U : LocalUnitalSetting B ι}

/-- (11.18) is invertible when the counit of `(diag)_! ⊣ (diag)^!` is. -/
theorem isIso_unitMap {X Y L : B} (D : SmallDiagonal X Y) {F : L ⟶ X} {Φ : L ⟶ Y}
    (e : Φ ≫ D.diagPull ≅ F) [IsIso D.diagAdj.counit] : IsIso (D.unitMap e) := by
  unfold SmallDiagonal.unitMap bicategoricalComp
  infer_instance

/-- Axiom 1 holds when every `(diag_Z)_!` is fully faithful (invertible counit). -/
theorem axiomOne_of_isIso_counit (F : LocalGlobalFunctor U)
    (h : ∀ i, IsIso (U.small i).diagAdj.counit) : F.GlobalUnitalityAxiomOne := fun i =>
  haveI := h i
  isIso_unitMap _ _

/-- Axiom 2 holds when every `(pr_small,Z)_!` is fully faithful (invertible unit). -/
theorem axiomTwo_of_isIso_unit (F : LocalGlobalFunctor U)
    (h' : ∀ i, IsIso (U.small i).smallAdj.unit) : F.GlobalUnitalityAxiomTwo := fun i _ => by
  have := h' i
  unfold LocalGlobalFunctor.axiomTwoMap
  rw [Bicategory.Adjunction.homEquiv₂_apply]
  infer_instance

/-- (11.18) factors as `e⁻¹` followed by `Φ ◁ kappa`. -/
theorem unitMap_eq_kappa {X Y L : B} (D : SmallDiagonal X Y) {F : L ⟶ X} {Φ : L ⟶ Y}
    (e : Φ ≫ D.diagPull ≅ F) : D.unitMap e = e.inv ≫ Φ ◁ D.kappa := by
  unfold SmallDiagonal.unitMap SmallDiagonal.kappa
  bicategory

/-- (11.25) is compatible with (11.16) via the square (11.24) (GLC II §11.4.7). -/
theorem lax_insUnitUnit_compat {V : UnitalRefinement U} (F : LaxUnitalLocalGlobalFunctor V)
    (i : ι) :
    F.insUnitUnit i ≫ (F.insUnitIntegralIso i).hom = F.toLocalGlobalFunctor.insUnitUnit i := by
  have hk : (V.diagRestrict i).inv ≫ (V.smallUntl i).kappa ≫ (V.pushRestrict i).hom =
      V.restrict i ◁ (U.small i).kappa := by
    rw [V.kappa_restrict i, Iso.inv_hom_id_assoc]
  unfold LaxUnitalLocalGlobalFunctor.insUnitUnit LocalGlobalFunctor.insUnitUnit
    LaxUnitalLocalGlobalFunctor.insUnitIntegralIso
  rw [unitMap_eq_kappa, unitMap_eq_kappa, F.laxDiag_eq]
  simp only [Iso.trans_inv, Iso.trans_hom, Bicategory.whiskerLeftIso_hom,
    Bicategory.whiskerLeftIso_inv, Bicategory.whiskerRightIso_hom, Bicategory.whiskerRightIso_inv,
    Iso.symm_inv, Iso.symm_hom, Category.assoc]
  rw [← Bicategory.whiskerLeft_comp_assoc, ← Bicategory.whiskerLeft_comp_assoc, Category.assoc, hk,
    Bicategory.associator_inv_naturality_right_assoc, Iso.hom_inv_id_assoc,
    ← Bicategory.whisker_exchange_assoc, ← Bicategory.comp_whiskerRight, Iso.inv_hom_id,
    Bicategory.id_whiskerRight, Category.comp_id]

/-- (11.17) is natural in `F`: the square of (11.16) at a morphism `α : F ⟶ G`, at each `Z`. -/
theorem insUnitUnit_natural {F G : LocalGlobalFunctor U} (α : F ⟶ G) (i : ι) :
    α.app i ≫ G.insUnitUnit i = F.insUnitUnit i ≫ (U.insUnitIntegral.map α.app) i :=
  congrFun ((LocalGlobalFunctor.insUnitUnitNatTrans U).naturality α) i

/-- (11.25) is natural in the lax unital `F`: its square at a morphism `α : F ⟶ G`, at each `Z`. -/
theorem lax_insUnitUnit_natural {V : UnitalRefinement U} {F G : LaxUnitalLocalGlobalFunctor V}
    (α : F ⟶ G) (i : ι) :
    α.base.app i ≫ G.insUnitUnit i = F.insUnitUnit i ≫ α.lax i ▷ (V.smallUntl i).smallPush :=
  congrFun ((LaxUnitalLocalGlobalFunctor.insUnitUnitNatTrans V).naturality α) i

/-- The square (11.24) is natural in the lax unital `F`, at each `Z`. -/
theorem lax_insUnitIntegralIso_natural {V : UnitalRefinement U}
    {F G : LaxUnitalLocalGlobalFunctor V} (α : F ⟶ G) (i : ι) :
    α.lax i ▷ (V.smallUntl i).smallPush ≫ (G.insUnitIntegralIso i).hom =
      (F.insUnitIntegralIso i).hom ≫
        (U.insUnit i ◁ α.base.app (U.sub i)) ▷ (U.small i).smallPush :=
  congrFun ((LaxUnitalLocalGlobalFunctor.insUnitIntegralNatIso V).hom.naturality α) i

/-- `F` is globally unital when `(diag_Z)_!` and `(pr_small,Z)_!` are fully faithful for all `Z`. -/
theorem isGlobalUnital_of_isIso (F : LocalGlobalFunctor U)
    (h : ∀ i, IsIso (U.small i).diagAdj.counit) (h' : ∀ i, IsIso (U.small i).smallAdj.unit) :
    F.IsGlobalUnital :=
  ⟨axiomOne_of_isIso_counit F h, axiomTwo_of_isIso_unit F h'⟩

end Abstract

theorem gcDouble : GaloisConnection (fun n : ℕ => 2 * n) (fun m => m / 2) :=
  fun n m => show 2 * n ≤ m ↔ n ≤ m / 2 by omega

theorem gcOdd : GaloisConnection (fun m : ℕ => (m + 1) / 2) (fun n => 2 * n) :=
  fun m n => show (m + 1) / 2 ≤ n ↔ m ≤ 2 * n by omega

theorem gcEven : GaloisConnection (fun m : ℕ => m / 2) (fun n => 2 * n + 1) :=
  fun m n => show m / 2 ≤ n ↔ m ≤ 2 * n + 1 by omega

/-- The 2-isomorphism between functors into `ℕ` that agree on objects. -/
def natIso {F G : ℕ ⥤ ℕ} (h : ∀ n, F.obj n = G.obj n) : F.toCatHom ≅ G.toCatHom :=
  Cat.Hom.isoMk (NatIso.ofComponents (fun n => eqToIso (h n)) fun _ => Subsingleton.elim _ _)

/-- The value at `n` of a 1-morphism `ℕ → ℕ` of `Cat`, as a natural number. -/
def ev (F : Cat.of ℕ ⟶ Cat.of ℕ) (n : ℕ) : ℕ := F.toFunctor.obj n

/-- 2-cells between functors into the poset `ℕ` are equal. -/
theorem hom₂_ext {F G : Cat.of ℕ ⟶ Cat.of ℕ} (α β : F ⟶ G) : α = β :=
  Cat.Hom₂.ext (NatTrans.ext (funext fun n =>
    (fun (a b : ℕ) (f g : a ⟶ b) => Subsingleton.elim f g) (ev F n) (ev G n) _ _))

/-- A 2-cell between functors into `ℕ` is invertible if its target is below its source. -/
theorem isIso_of_ge {F G : Cat.of ℕ ⟶ Cat.of ℕ} (α : F ⟶ G) (h : ∀ n, ev G n ≤ ev F n) :
    IsIso α :=
  ⟨⟨⟨{ app := fun n => homOfLE (X := ℕ) (h n), naturality := fun _ _ _ => rfl }⟩,
    Cat.Hom₂.ext (NatTrans.ext (funext fun _ => rfl)),
    Cat.Hom₂.ext (NatTrans.ext (funext fun _ => rfl))⟩⟩

/-- The setting with one test space, fibres `ℕ`, `ins.unit = f`, `(diag)_! ⊣ (diag)^!` the
connection `2· ⊣ ⌊·/2⌋` and `(pr_small)_! ⊣ (pr_small)^!` the connection `p ⊣ q`. -/
abbrev natSetting (f p q : ℕ → ℕ) (hf : Monotone f) (gc : GaloisConnection p q)
    (hfi : ∀ n, f n / 2 = n) (hpi : ∀ n, p (2 * n) = n) : LocalUnitalSetting Cat.{0, 0} Unit where
  loc _ := Cat.of ℕ
  glob _ := Cat.of ℕ
  sub _ := ()
  insUnit _ := hf.functor.toCatHom
  diagLoc _ := gcDouble.monotone_u.functor.toCatHom
  diagIns _ := natIso (F := hf.functor ⋙ gcDouble.monotone_u.functor) (G := 𝟭 ℕ) hfi
  small _ :=
    { diagPush := gcDouble.monotone_l.functor.toCatHom
      diagPull := gcDouble.monotone_u.functor.toCatHom
      diagAdj := gcDouble.adjunction.toCat
      smallPush := gc.monotone_l.functor.toCatHom
      smallPull := gc.monotone_u.functor.toCatHom
      smallAdj := gc.adjunction.toCat
      smallDiag :=
        natIso (F := gcDouble.monotone_l.functor ⋙ gc.monotone_l.functor) (G := 𝟭 ℕ) hpi }

/-- The setting `odd`: `ins.unit = 2·+1`, `(pr_small)_! = ⌈·/2⌉`. -/
abbrev oddSetting : LocalUnitalSetting Cat.{0, 0} Unit :=
  natSetting (fun n => 2 * n + 1) (fun m => (m + 1) / 2) (fun n => 2 * n)
    (fun a b h => show 2 * a + 1 ≤ 2 * b + 1 by omega) gcOdd
    (fun n => show (2 * n + 1) / 2 = n by omega) (fun n => show (2 * n + 1) / 2 = n by omega)

/-- The setting `even`: `ins.unit = 2·`, `(pr_small)_! = ⌊·/2⌋`. -/
abbrev evenSetting : LocalUnitalSetting Cat.{0, 0} Unit :=
  natSetting (fun n => 2 * n) (fun m => m / 2) (fun n => 2 * n + 1)
    (fun a b h => show 2 * a ≤ 2 * b by omega) gcEven
    (fun n => show 2 * n / 2 = n by omega) (fun n => show 2 * n / 2 = n by omega)

/-- The identity local-to-global functor of `odd`. -/
def oddF : LocalGlobalFunctor oddSetting where
  app _ := 𝟙 _
  diagComm _ := λ_ _ ≪≫ (ρ_ _).symm

/-- The identity local-to-global functor of `even`. -/
def evenF : LocalGlobalFunctor evenSetting where
  app _ := 𝟙 _
  diagComm _ := λ_ _ ≪≫ (ρ_ _).symm

/-- In `odd`, `∫ins.unit` of the identity is `n ↦ (pr_small)_!(ins.unit n) = ⌈(2n+1)/2⌉ = n + 1`. -/
theorem odd_insUnitIntegral (n : ℕ) :
    ev ((oddSetting.insUnitIntegral.obj oddF.app) ()) n = n + 1 :=
  show (2 * n + 1 + 1) / 2 = n + 1 by omega

/-- Axiom 1 fails in `odd`: the component of (11.40) at `0` is `0 ≤ 1`, not invertible. -/
theorem odd_not_axiomOne : ¬ oddF.GlobalUnitalityAxiomOne := fun h => by
  have := h ()
  have h1 : ((2 * 0 + 1 + 1) / 2 : ℕ) ≤ 0 :=
    leOfHom (X := ℕ) ((Cat.Hom.toNatIso (asIso (oddF.insUnitUnit ()))).inv.app (0 : ℕ))
  omega

/-- Axiom 1 holds in `even`: the component of (11.40) at `n` is `n ≤ ⌊2n/2⌋ = n`. -/
theorem even_axiomOne : evenF.GlobalUnitalityAxiomOne := fun _ =>
  isIso_of_ge _ fun n => show 2 * n / 2 ≤ n by omega

/-- Axiom 2 fails in `even` (where Axiom 1 holds): (11.41) at `0` is `2·0 ≤ 2·0 + 1`. -/
theorem even_not_axiomTwo : ¬ evenF.GlobalUnitalityAxiomTwo := fun h => by
  have i1 := even_axiomOne ()
  have i2 := h () i1
  have h1 : (2 * 0 + 1 : ℕ) ≤ 2 * 0 :=
    leOfHom (X := ℕ) ((Cat.Hom.toNatIso (asIso (evenF.axiomTwoMap ()))).inv.app (0 : ℕ))
  omega

/-- `even` satisfies Axiom 1 but is not globally unital. -/
theorem even_not_isGlobalUnital : ¬ evenF.IsGlobalUnital := fun ⟨_, h2⟩ => even_not_axiomTwo h2

instance : Bicategory.IsRightAdjoint gcOdd.monotone_u.functor.toCatHom :=
  .mk gcOdd.adjunction.toCat

instance : Bicategory.IsRightAdjoint (𝟙 (Cat.of ℕ)) := .mk (Bicategory.Adjunction.id _)

/-- In `odd`, with `ω = 2·` (so `C^c_• = ⌈·/2⌉`), `F_{∫_Z}(m) = ⌈m/2⌉`. -/
theorem odd_integrated (m : ℕ) :
    ev (oddF.integrated () gcOdd.monotone_u.functor.toCatHom) m = (m + 1) / 2 := by
  have A := Adjunction.ofCat
    (Bicategory.Adjunction.ofIsRightAdjoint gcOdd.monotone_u.functor.toCatHom)
  have h1 : m ≤ 2 * ev (Bicategory.leftAdjoint gcOdd.monotone_u.functor.toCatHom) m :=
    leOfHom (X := ℕ) (A.unit.app m)
  have h2 : ev (Bicategory.leftAdjoint gcOdd.monotone_u.functor.toCatHom) m ≤ (m + 1) / 2 :=
    leOfHom (X := ℕ)
    ((A.homEquiv m ((m + 1) / 2)).symm (homOfLE (X := ℕ) (show m ≤ 2 * ((m + 1) / 2) by omega)))
  exact (fun (y : ℕ) (h1 : m ≤ 2 * y) (h2 : y ≤ (m + 1) / 2) =>
    show y = (m + 1) / 2 by omega) _ h1 h2

/-- Degenerate case `Z = pt` (`ω = Id`, `C^c_•(pt, −) = Id`): `F_{∫_Z} = F_Z`, here `m ↦ m`. -/
theorem odd_integrated_point (m : ℕ) :
    ev (oddF.integrated () (𝟙 (Cat.of ℕ))) m = m := by
  have A := Adjunction.ofCat (Bicategory.Adjunction.ofIsRightAdjoint (𝟙 (Cat.of ℕ)))
  have h1 : m ≤ ev (Bicategory.leftAdjoint (𝟙 (Cat.of ℕ))) m := leOfHom (X := ℕ) (A.unit.app m)
  have h2 : ev (Bicategory.leftAdjoint (𝟙 (Cat.of ℕ))) m ≤ m :=
    leOfHom (X := ℕ) ((A.homEquiv m m).symm (homOfLE (X := ℕ) (le_refl m)))
  exact le_antisymm h2 h1

/-- The unital refinement of `odd` with `Z⊆,untl = Z⊆` and `t^! = Id`. -/
abbrev oddRefinement : UnitalRefinement oddSetting where
  globUntl _ := Cat.of ℕ
  smallUntl _ := oddSetting.small ()
  restrict _ := 𝟙 _
  pushRestrict _ := (λ_ _).symm
  diagRestrict _ := (λ_ _).symm
  kappa_restrict _ := hom₂_ext _ _

/-- The lax unital functor over `oddRefinement` whose lax functor (11.30) is `ins.unit`. -/
def oddLax : LaxUnitalLocalGlobalFunctor oddRefinement where
  toLocalGlobalFunctor := oddF
  lax _ := oddSetting.insUnit ()
  laxDiag _ := oddSetting.diagIns ()
  laxRestrict _ := Iso.refl _
  laxDiag_eq _ := Iso.ext (hom₂_ext _ _)

/-- In `odd`, `F^{untl,∫ins.unit}` is `n ↦ n + 1`: it sends `n` to the unital small
pushforward of `2n+1`, which is `(2n+1+1)/2 = n + 1`. -/
theorem oddLax_insUnitIntegral (n : ℕ) : ev (oddLax.insUnitIntegral ()) n = n + 1 :=
  show (2 * n + 1 + 1) / 2 = n + 1 by omega

/-- In `odd`, the transformation (11.25) `F → F^{untl,∫ins.unit}` is not invertible (`0 ≤ 1`). -/
theorem oddLax_not_isIso_insUnitUnit : ¬ IsIso (oddLax.insUnitUnit ()) := fun h => by
  have h1 : ((2 * 0 + 1 + 1) / 2 : ℕ) ≤ 0 :=
    leOfHom (X := ℕ) ((Cat.Hom.toNatIso (asIso (oddLax.insUnitUnit ()))).inv.app (0 : ℕ))
  omega

/-- `F_Z = ⌊·/2⌋` over `odd`; it commutes with `(diag)^! = ⌊·/2⌋`. -/
def halfF : LocalGlobalFunctor oddSetting where
  app _ := gcDouble.monotone_u.functor.toCatHom
  diagComm _ := natIso (F := gcDouble.monotone_u.functor ⋙ gcDouble.monotone_u.functor)
    (G := gcDouble.monotone_u.functor ⋙ gcDouble.monotone_u.functor) fun _ => rfl

/-- For `F_Z = ⌊·/2⌋` in `odd`, `F^{∫ins.unit}(n) = ⌈⌊(2n+1)/2⌋/2⌉ = ⌈n/2⌉`. -/
theorem half_insUnitIntegral (n : ℕ) :
    ev ((oddSetting.insUnitIntegral.obj halfF.app) ()) n = (n + 1) / 2 :=
  show ((2 * n + 1) / 2 + 1) / 2 = (n + 1) / 2 by omega

theorem gcQuadDiag : GaloisConnection (fun n : ℕ => 4 * n) (fun m => m / 4) :=
  fun n m => show 4 * n ≤ m ↔ n ≤ m / 4 by omega

theorem gcUntlSmall : GaloisConnection (fun m : ℕ => (m / 2 + 1) / 2) (fun n => 4 * n + 1) :=
  fun m n => show (m / 2 + 1) / 2 ≤ n ↔ m ≤ 4 * n + 1 by omega

/-- The unital refinement of `odd` with `t^! = ⌊·/2⌋`, `(diag^untl)_! ⊣ (diag^untl)^!` the
connection `4· ⊣ ⌊·/4⌋`, and the unital small pushforward given by `⌈⌊·/2⌋/2⌉ ⊣ 4·+1`
(`≠ (pr_small)_!`). -/
abbrev halfRefinement : UnitalRefinement oddSetting where
  globUntl _ := Cat.of ℕ
  smallUntl _ :=
    { diagPush := gcQuadDiag.monotone_l.functor.toCatHom
      diagPull := gcQuadDiag.monotone_u.functor.toCatHom
      diagAdj := gcQuadDiag.adjunction.toCat
      smallPush := gcUntlSmall.monotone_l.functor.toCatHom
      smallPull := gcUntlSmall.monotone_u.functor.toCatHom
      smallAdj := gcUntlSmall.adjunction.toCat
      smallDiag := natIso (F := gcQuadDiag.monotone_l.functor ⋙ gcUntlSmall.monotone_l.functor)
        (G := 𝟭 ℕ) fun n => show (4 * n / 2 + 1) / 2 = n by omega }
  restrict _ := gcDouble.monotone_u.functor.toCatHom
  pushRestrict _ := natIso (F := gcUntlSmall.monotone_l.functor)
    (G := gcDouble.monotone_u.functor ⋙ gcOdd.monotone_l.functor) fun _ => rfl
  diagRestrict _ := natIso (F := gcQuadDiag.monotone_u.functor)
    (G := gcDouble.monotone_u.functor ⋙ gcDouble.monotone_u.functor)
    fun m => show m / 4 = m / 2 / 2 by omega
  kappa_restrict _ := hom₂_ext _ _

/-- The lax unital functor over `halfRefinement` with forgetful image `halfF` and lax
functor (11.30) `n ↦ 2n`. -/
def halfLax : LaxUnitalLocalGlobalFunctor halfRefinement where
  toLocalGlobalFunctor := halfF
  lax _ := gcDouble.monotone_l.functor.toCatHom
  laxDiag _ := natIso (F := gcDouble.monotone_l.functor ⋙ gcQuadDiag.monotone_u.functor)
    (G := gcDouble.monotone_u.functor) fun n => show 2 * n / 4 = n / 2 by omega
  laxRestrict _ := natIso (F := gcDouble.monotone_l.functor ⋙ gcDouble.monotone_u.functor)
    (G := (oddSetting.insUnit ()).toFunctor ⋙ gcDouble.monotone_u.functor)
    fun n => show 2 * n / 2 = (2 * n + 1) / 2 by omega
  laxDiag_eq _ := Iso.ext (hom₂_ext _ _)

/-- In `half`, `F^{untl,∫ins.unit}(n) = ⌈⌊2n/2⌋/2⌉ = ⌈n/2⌉`, matching `∫ins.unit` (11.24). -/
theorem halfLax_insUnitIntegral (n : ℕ) : ev (halfLax.insUnitIntegral ()) n = (n + 1) / 2 :=
  show (2 * n / 2 + 1) / 2 = (n + 1) / 2 by omega

/-- The 2-cell `F ⟶ G` between functors into `ℕ` that lie pointwise below each other. -/
def leCell {F G : Cat.of ℕ ⟶ Cat.of ℕ} (h : ∀ n, ev F n ≤ ev G n) : F ⟶ G :=
  ⟨{ app := fun n => homOfLE (X := ℕ) (h n), naturality := fun _ _ _ => rfl }⟩

/-- A morphism `halfF → oddF` in `Funct^{loc→glob}` over `odd`: the 2-cell `⌊n/2⌋ ≤ n`, not
invertible (at `n = 1`, `0 < 1`), compatible with the `(diag)^!`-squares. -/
def halfToId : LocalGlobalFunctor.Hom halfF oddF where
  app _ := leCell fun n => show n / 2 ≤ n by omega
  comm _ := hom₂_ext _ _

/-- `halfToId` is not invertible: its inverse would give `1 ≤ ⌊1/2⌋ = 0`. -/
theorem halfToId_not_isIso : ¬ IsIso (halfToId.app ()) := fun h => by
  have h1 : (1 : ℕ) ≤ 1 / 2 :=
    leOfHom (X := ℕ) ((Cat.Hom.toNatIso (asIso (halfToId.app ()))).inv.app (1 : ℕ))
  omega

/-- The lax unital functor over `halfRefinement` with forgetful image the identity `oddF`
and lax functor (11.30) `n ↦ 4n + 2` (`⌊(4n+2)/4⌋ = n`, `⌊(4n+2)/2⌋ = 2n + 1`). -/
def idLax : LaxUnitalLocalGlobalFunctor halfRefinement where
  toLocalGlobalFunctor := oddF
  lax _ := (show Monotone fun n : ℕ => 4 * n + 2 from
    fun a b h => show 4 * a + 2 ≤ 4 * b + 2 by omega).functor.toCatHom
  laxDiag _ := natIso (G := 𝟭 ℕ) fun n => show (4 * n + 2) / 4 = n by omega
  laxRestrict _ := natIso (G := (oddSetting.insUnit ()).toFunctor ⋙ 𝟭 ℕ)
    fun n => show (4 * n + 2) / 2 = 2 * n + 1 by omega
  laxDiag_eq _ := Iso.ext (hom₂_ext _ _)

/-- A morphism `halfLax → idLax` in `Funct^{loc→glob,lax-untl}` over `halfRefinement`: base
`halfToId` (`⌊n/2⌋ ≤ n`) and lax 2-cell `2n ≤ 4n + 2`, compatible with `laxDiag`, `laxRestrict`.
-/
def halfLaxToIdLax : LaxUnitalLocalGlobalFunctor.Hom halfLax idLax where
  base := halfToId
  lax _ := leCell fun n => show 2 * n ≤ 4 * n + 2 by omega
  laxDiag_comm _ := hom₂_ext _ _
  laxRestrict_comm _ := hom₂_ext _ _

section Unitalization

open SSet SSet.UnitalRanSheaf

attribute [local instance] SSet.QCat.instCategoryHom

variable {P : Type u} {A : UnitalRanSheaf P} {G : QCat.{u}}

theorem hom_id_comp {F F' : A.RightLaxUnitalFunctor G} (α : F.Hom F') :
    (RightLaxUnitalFunctor.Hom.id F).comp α = α :=
  RightLaxUnitalFunctor.Hom.ext (funext fun _ => funext fun _ => Category.id_comp _)

theorem hom_comp_id {F F' : A.RightLaxUnitalFunctor G} (α : F.Hom F') :
    α.comp (RightLaxUnitalFunctor.Hom.id F') = α :=
  RightLaxUnitalFunctor.Hom.ext (funext fun _ => funext fun _ => Category.comp_id _)

theorem hom_assoc {F F' F'' F''' : A.RightLaxUnitalFunctor G} (α : F.Hom F') (β : F'.Hom F'')
    (γ : F''.Hom F''') : (α.comp β).comp γ = α.comp (β.comp γ) :=
  RightLaxUnitalFunctor.Hom.ext (funext fun _ => funext fun _ => Category.assoc _ _ _)

/-- A unitalization is strictly unital. -/
theorem unitalization_isStrict {F₀ F : A.RightLaxUnitalFunctor G} {η : F₀.Hom F}
    (h : RightLaxUnitalFunctor.IsUnitalization η) : F.IsStrict :=
  h.1

/-- The unit of an integration datum for `∫ins.unit ⊣ ι` (GLC II §11.4.8) is a unitalization. -/
theorem integration_isUnitalization {F₀ : A.RightLaxUnitalFunctor G} (I : F₀.Integration) :
    RightLaxUnitalFunctor.IsUnitalization I.eta :=
  ⟨I.isStrict, fun hF' α => I.existsUnique hF' α⟩

/-- The unitalization of a strictly unital `F₀` is `F₀` itself: `η` is invertible. -/
theorem unitalization_of_isStrict {F₀ F : A.RightLaxUnitalFunctor G} (hF₀ : F₀.IsStrict)
    {η : F₀.Hom F} (h : RightLaxUnitalFunctor.IsUnitalization η) :
    ∃ β : F.Hom F₀, η.comp β = RightLaxUnitalFunctor.Hom.id F₀ ∧
      β.comp η = RightLaxUnitalFunctor.Hom.id F := by
  obtain ⟨β, hβ, -⟩ := h.2 hF₀ (RightLaxUnitalFunctor.Hom.id F₀)
  refine ⟨β, hβ, (h.2 h.1 η).unique ?_ (hom_comp_id η)⟩
  rw [← hom_assoc, hβ, hom_id_comp]

end Unitalization

/-- A morphism of monads on one category (Mathlib's `MonadHom`) is a map of monads along `𝟭`. -/
theorem laxHom_of_monadHom {C : Type*} [Category C] {T T' : Monad C} (f : T ⟶ T') :
    Nonempty (T.LaxHom T' (𝟭 C)) :=
  ⟨{ app := { app := fun X => f.app X, naturality := fun _ _ g => f.naturality g }
     app_η := fun X => f.app_η X
     app_μ := fun X => by
       have n := f.naturality (f.app X)
       dsimp only [Functor.id_obj, Functor.id_map]
       rw [f.app_μ, n, Category.assoc] }⟩

/-- The composite `M^loc_κ → M^inf` along `Loc^QCoh` is compatible with the units. -/
theorem kacMoody_comp_unit {Rep KL Q Q' : Type*} [Category Rep] [Category KL] [Category Q]
    [Category Q'] {ind : Rep ⥤ KL} {oblv : KL ⥤ Rep} {indAdj : Adjunction ind oblv}
    {kmInd : Q ⥤ Q'} {kmOblv : Q' ⥤ Q} {kmAdj : Adjunction kmInd kmOblv} {loc : Rep ⥤ Q}
    (m : KacMoodyMonadMaps indAdj kmAdj loc) (X : Rep) :
    loc.map (indAdj.toMonad.η.app X) ≫ m.locGlob.app.app X ≫ m.globInf.app (loc.obj X) =
      kmAdj.toMonad.η.app (loc.obj X) := by
  rw [← Category.assoc, m.locGlob.app_η, m.globInf.app_η]

/-- Degenerate case `Loc = 𝟭`: the composite `M^loc_κ → M^glob → M^inf` is a morphism of monads on
one category (Mathlib's `MonadHom`). -/
theorem kacMoody_degenerate {C KL Q' : Type*} [Category C] [Category KL] [Category Q']
    {ind : C ⥤ KL} {oblv : KL ⥤ C} {indAdj : ind ⊣ oblv} {kmInd : C ⥤ Q'} {kmOblv : Q' ⥤ C}
    {kmAdj : kmInd ⊣ kmOblv} (m : KacMoodyMonadMaps indAdj kmAdj (𝟭 C)) :
    ∃ f : indAdj.toMonad ⟶ kmAdj.toMonad, ∀ X, f.app X = m.locGlob.app.app X ≫ m.globInf.app X :=
  ⟨{ app := fun X => m.locGlob.app.app X ≫ m.globInf.app X
     naturality := fun X Y f => by
       have h := m.locGlob.app.naturality f
       dsimp only [Functor.comp_map, Functor.id_map] at h ⊢
       rw [reassoc_of% h, m.globInf.naturality, Category.assoc]
     app_η := fun X => by
       have h := m.locGlob.app_η X
       dsimp only [Functor.id_map, Functor.id_obj] at h ⊢
       rw [reassoc_of% h, m.globInf.app_η]
     app_μ := fun X => by
       have h := m.locGlob.app_μ X
       have n := m.locGlob.app.naturality (m.locGlob.app.app X ≫ m.globInf.app X)
       dsimp only [Functor.id_map, Functor.id_obj, Functor.comp_map] at h n ⊢
       rw [reassoc_of% h, m.globInf.app_μ]
       simp only [Category.assoc] at n ⊢
       rw [reassoc_of% n, Functor.map_comp, Category.assoc] }, fun _ => rfl⟩

/-- `QCoh(Bun_G) ⊗ D-mod(Z)` modelled as `ℕ × Discrete Bool` (`Discrete Bool` the `Id`
factor). -/
abbrev KMQ : Type := ℕ × Discrete Bool

/-- `KMQ` is thin. -/
theorem kmq_hom_ext {X Y : KMQ} (f g : X ⟶ Y) : f = g :=
  Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)

theorem gcQuad : GaloisConnection (fun m : ℕ => (m + 3) / 4) (fun n => 4 * n) :=
  fun m n => show (m + 3) / 4 ≤ n ↔ m ≤ 4 * n by omega

/-- `(ind ⊗ Id) ⊣ (oblv ⊗ Id)` on `KMQ` from a Galois connection `ind ⊣ oblv` on `ℕ`;
its monad is `(oblv ∘ ind) ⊗ Id`. -/
def prodAdj {l u : ℕ → ℕ} (gc : GaloisConnection l u) :
    gc.monotone_l.functor.prod (𝟭 (Discrete Bool)) ⊣
      gc.monotone_u.functor.prod (𝟭 (Discrete Bool)) :=
  Adjunction.mkOfUnitCounit
    { unit := { app := fun X => (homOfLE (gc.le_u_l X.1), 𝟙 X.2)
                naturality := fun _ _ _ => kmq_hom_ext _ _ }
      counit := { app := fun X => (homOfLE (gc.l_u_le X.1), 𝟙 X.2)
                  naturality := fun _ _ _ => kmq_hom_ext _ _ }
      left_triangle := NatTrans.ext (funext fun _ => kmq_hom_ext _ _)
      right_triangle := NatTrans.ext (funext fun _ => kmq_hom_ext _ _) }

/-- `Loc : ℕ → KMQ`, `n ↦ (n, false)`. -/
def kmLoc : ℕ ⥤ KMQ := (𝟭 ℕ).prod' ((Functor.const ℕ).obj ⟨false⟩)

/-- `M^loc = 2⌈·/2⌉` on `ℕ`, `M^glob = (2⌈·/2⌉) ⊗ Id` and `M^inf = (4⌈·/4⌉) ⊗ Id` on `KMQ`;
`M^glob → M^inf` is `2⌈n/2⌉ ≤ 4⌈n/4⌉`. -/
def kmMaps : KacMoodyMonadMaps gcOdd.adjunction (prodAdj gcQuad) kmLoc where
  glob := (prodAdj gcOdd).toMonad
  locGlob :=
    { app := { app := fun _ => (homOfLE le_rfl, 𝟙 _), naturality := fun _ _ _ => kmq_hom_ext _ _ }
      app_η := fun _ => kmq_hom_ext _ _
      app_μ := fun _ => kmq_hom_ext _ _ }
  globInf :=
    { app := fun X => (homOfLE (show 2 * ((X.1 + 1) / 2) ≤ 4 * ((X.1 + 3) / 4) by omega), 𝟙 _)
      naturality := fun _ _ _ => kmq_hom_ext _ _
      app_η := fun _ => kmq_hom_ext _ _
      app_μ := fun _ => kmq_hom_ext _ _ }

/-- In `kmMaps`, `M^glob → M^inf` at `(1, true)` is `(2, true) ⟶ (4, true)`, not an identity. -/
theorem kmMaps_globInf_one : (kmMaps.glob : KMQ ⥤ KMQ).obj (1, ⟨true⟩) = (2, ⟨true⟩) ∧
    ((prodAdj gcQuad).toMonad : KMQ ⥤ KMQ).obj (1, ⟨true⟩) = (4, ⟨true⟩) := ⟨rfl, rfl⟩

/-- In `kmMaps`, `M^glob ≠ M^inf`. -/
theorem kmMaps_glob_ne_inf : kmMaps.glob ≠ (prodAdj gcQuad).toMonad := fun h => by
  have := congrArg (fun T : Monad KMQ => ((T : KMQ ⥤ KMQ).obj (1, ⟨true⟩)).1) h
  exact absurd this (by decide)

/-- For `F ⊣ G` and a monad `T'` on `D`, the map of monads `GF → T'` along `F`,
`F G F → F → T' F` (the counit of `F ⊣ G`, then the unit of `T'`). -/
def adjLaxHom {C D : Type*} [Category C] [Category D] {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    (T' : Monad D) : adj.toMonad.LaxHom T' F where
  app :=
    { app := fun X => adj.counit.app (F.obj X) ≫ T'.η.app (F.obj X)
      naturality := fun X Y f => by
        show F.map (G.map (F.map f)) ≫ adj.counit.app (F.obj Y) ≫ T'.η.app (F.obj Y) =
          (adj.counit.app (F.obj X) ≫ T'.η.app (F.obj X)) ≫ T'.map (F.map f)
        rw [adj.counit_naturality_assoc, Category.assoc]
        exact congrArg (adj.counit.app (F.obj X) ≫ ·) (T'.η.naturality (F.map f)) }
  app_η X := by
    show F.map (adj.unit.app X) ≫ adj.counit.app (F.obj X) ≫ T'.η.app (F.obj X) = _
    rw [← Category.assoc]
    erw [adj.left_triangle_components, Category.id_comp]
  app_μ X := by
    show F.map (G.map (adj.counit.app (F.obj X))) ≫ adj.counit.app (F.obj X) ≫
        T'.η.app (F.obj X) = (adj.counit.app (F.obj (G.obj (F.obj X))) ≫
        T'.η.app (F.obj (G.obj (F.obj X)))) ≫
        T'.map (adj.counit.app (F.obj X) ≫ T'.η.app (F.obj X)) ≫ T'.μ.app (F.obj X)
    rw [Functor.map_comp, Category.assoc, Category.assoc, T'.right_unit, Category.comp_id]
    erw [adj.counit_naturality_assoc]
    exact congrArg (adj.counit.app _ ≫ ·) (T'.η.naturality (adj.counit.app (F.obj X)))

/-- The Ran space of `P`, nonempty finite subsets of `P`. -/
abbrev RanSet (P : Type) : Type := {S : Finset P // S.Nonempty}

/-- A test space `Z → Ran P`. -/
structure TestSpace (P : Type) where
  carrier : Type
  pt : carrier → RanSet P

namespace TestSpace

variable {P : Type} (Z : TestSpace P)

/-- `Z⊆ = {(z, x') | x_z ⊆ x'}`, over `Ran` by `(z, x') ↦ x'`. -/
def sub : TestSpace P where
  carrier := {p : Z.carrier × RanSet P // (Z.pt p.1).1 ⊆ p.2.1}
  pt p := p.1.2

/-- `diag_Z : Z → Z⊆`, `z ↦ (z, x_z)`. -/
def diag : Z.carrier ⟶ Z.sub.carrier := TypeCat.ofHom fun z => ⟨(z, Z.pt z), subset_refl _⟩

/-- `pr_small,Z : Z⊆ → Z`, `(z, x') ↦ z`. -/
def pr : Z.sub.carrier ⟶ Z.carrier := TypeCat.ofHom fun (p : Z.sub.carrier) => p.1.1

/-- `pr_small ∘ diag_Z = id`. -/
theorem diag_pr : Z.diag ≫ Z.pr = 𝟙 _ := rfl

/-- `D-mod(Z)`, sheaves of sets on `Z`, as an object of `Cat`. -/
abbrev DMod : Cat.{0, 1} := Cat.of (Over Z.carrier)

/-- The test space `Z = Ran P`. -/
def ran (P : Type) : TestSpace P := ⟨RanSet P, id⟩

end TestSpace

open TestSpace

/-- `(diag_Z)_! ⊣ (diag_Z)^!`, `(pr_small)_! ⊣ (pr_small)^!` on sheaves of sets on `Z`,
`Z⊆`, with `(pr_small)_!(diag_Z)_! ≃ (pr_small ∘ diag_Z)_! = Id`. -/
def sheafSmallDiagonal {P : Type} (Z : TestSpace P) : SmallDiagonal Z.DMod Z.sub.DMod where
  diagPush := (Over.map Z.diag).toCatHom
  diagPull := (Over.pullback Z.diag).toCatHom
  diagAdj := (Over.mapPullbackAdj Z.diag).toCat
  smallPush := (Over.map Z.pr).toCatHom
  smallPull := (Over.pullback Z.pr).toCatHom
  smallAdj := (Over.mapPullbackAdj Z.pr).toCat
  smallDiag := Cat.Hom.isoMk ((Over.mapComp Z.diag Z.pr).symm ≪≫
    eqToIso (congrArg Over.map Z.diag_pr) ≪≫ Over.mapId Z.carrier)

/-- `SmallDiagonal` for sheaves of sets on the test space `Z = Ran (Fin 2)` and on its `Z⊆`:
`(diag)_! ⊣ (diag)^!` and `(pr_small)_! ⊣ (pr_small)^!` are `Σ_f ⊣ f^*` (GLC II §11.4.1). -/
def ranSmallDiag : SmallDiagonal (ran (Fin 2)).DMod (ran (Fin 2)).sub.DMod :=
  sheafSmallDiagonal (ran (Fin 2))

/-- The local unital setting of the unit crystal on sheaves of sets over the test spaces of
`Ran (Fin 2)`: `C^loc_Z = D-mod(Z)`, `ins.unit_Z = (pr_small)^!`, (11.7) from
`(pr_small ∘ diag_Z)^! = Id` (GLC II §11.4.1). -/
def ranUnit : LocalUnitalSetting Cat.{0, 1} (TestSpace (Fin 2)) where
  loc Z := Z.DMod
  glob Z := Z.DMod
  sub Z := Z.sub
  insUnit Z := (Over.pullback Z.pr).toCatHom
  diagLoc Z := (Over.pullback Z.diag).toCatHom
  diagIns Z := Cat.Hom.isoMk ((Over.pullbackComp Z.diag Z.pr).symm ≪≫
    eqToIso (congrArg (fun f => Over.pullback f) Z.diag_pr) ≪≫ Over.pullbackId)
  small Z := sheafSmallDiagonal Z

/-- The map of monads `(diag)^!(diag)_! → (pr_small)^!(pr_small)_!` along `(diag)_!` on sheaves
of sets on `Ran (Fin 2)`: the counit of `(diag)_! ⊣ (diag)^!`, then the unit of the second. -/
def ranLaxHom : (Over.mapPullbackAdj (ran (Fin 2)).diag).toMonad.LaxHom
    (Over.mapPullbackAdj (ran (Fin 2)).pr).toMonad (Over.map (ran (Fin 2)).diag) :=
  adjLaxHom (Over.mapPullbackAdj (ran (Fin 2)).diag) (Over.mapPullbackAdj (ran (Fin 2)).pr).toMonad

end AlgebraicGeometry.RanSpace.LocalGlobalSanity
