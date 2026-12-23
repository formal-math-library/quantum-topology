import Canon.AlgebraicGeometry.Perverse.Weight.Basic
import Canon.AlgebraicGeometry.Perverse.Weight.Basic.Sanity

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
open WeightBasicSanity

noncomputable section

namespace RT.Witnesses.AlgebraicGeometry.Perverse.Weight.Basic

/-- `Spec F̄₃` as an object of its own small étale site. -/
abbrev top : specFbarThree.Etale := Scheme.Etale.mk (𝟙 specFbarThree)

/-- The geometric point `id : Spec F̄₃ ⟶ Spec F̄₃` of the small étale site. -/
abbrev point : specFbarThree.smallEtaleTopology.Point := Scheme.pointSmallEtale (𝟙 specFbarThree)

/-- The fiber functor of the point `id` is corepresented by `Spec F̄₃`. -/
def corep : point.fiber.CorepresentableBy top where
  homEquiv := (Scheme.Etale.forgetFullyFaithful _).homEquiv
  homEquiv_comp _ _ := (Scheme.Etale.forget _).map_comp _ _

/-- `(Spec F̄₃, id)` is initial among the pointed étale neighbourhoods. -/
def isInitialElem : IsInitial (Functor.Elements.initialOfCorepresentableBy corep) :=
  Functor.Elements.isInitialOfCorepresentableBy _

/-- The tautological element of the fiber at `Spec F̄₃`. -/
abbrev x₀ : point.fiber.obj top := corep.homEquiv (𝟙 _)

/-- The stalk of a presheaf at the point `id` is its value on `Spec F̄₃`. -/
instance isIso_toPresheafFiber {A : Type*} [Category A] [HasColimitsOfSize.{0, 0} A]
    (P : specFbarThree.Etaleᵒᵖ ⥤ A) : IsIso (point.toPresheafFiber top x₀ P) :=
  IsColimit.isIso_ι_app_of_isTerminal (colimit.isColimit _) _ isInitialElem.op

/-- `Γ(Spec F̄₃, R) ≅ R` for the constant sheaf `R`. -/
def sectionsConstIso (R : Type) [CommRing R] :
    (constSheafFbarThree R).obj.obj (op top) ≅ ModuleCat.of R R :=
  asIso (point.toPresheafFiber top x₀ _) ≪≫
    (point.presheafToSheafCompSheafFiberIso (ModuleCat.{0} R)).app
      ((Functor.const _).obj (ModuleCat.of R R)) ≪≫
    (asIso (point.toPresheafFiber top x₀ ((Functor.const _).obj (ModuleCat.of R R)))).symm

/-- On the constant sheaf `R`, `c · id ≠ 0` for `c ≠ 0`: on `Γ ≅ R` it is `c · id`. -/
theorem smul_id_constSheaf_ne_zero (R : Type) [CommRing R] {c : R} (hc : c ≠ 0) :
    c • 𝟙 (constSheafFbarThree R).obj ≠ 0 := by
  intro h
  have h1 := congrArg (fun g => (sectionsConstIso R).inv ≫ g.app (op top) ≫
    (sectionsConstIso R).hom) h
  simp only [NatTrans.app_smul, NatTrans.id_app, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Iso.inv_hom_id, NatTrans.app_zero, Limits.zero_comp,
    Limits.comp_zero] at h1
  exact hc (by simpa using congrArg (fun g : ModuleCat.of R R ⟶ ModuleCat.of R R => g.hom 1) h1)

/-- The Frobenius `c · id` of `constTwist R c` is nonzero for `c ≠ 0`. -/
theorem constTwist_frob_ne_zero (R : Type) [CommRing R] {c : R} (hc : c ≠ 0) :
    (constTwist R c).frob ≠ 0 := by
  intro h
  apply smul_id_constSheaf_ne_zero R hc
  have h' : c • (pushforwardIdIso (constSheafFbarThree R)).hom = 0 := h
  have := congrArg (· ≫ (pushforwardIdIso (constSheafFbarThree R)).inv) h'
  simpa [Linear.smul_comp] using this

/-- The lax Weil sheaf `laxWeilSheafThree` has nonzero Frobenius. -/
theorem laxWeilSheafThree_frob_ne_zero : laxWeilSheafThree.frob ≠ 0 :=
  constTwist_frob_ne_zero ℤ (by norm_num)

/-- The Weil sheaf `ℚ(-1)` has nonzero Frobenius (its underlying sheaf is not zero). -/
theorem tateTwistWeilSheaf_frob_ne_zero : tateTwistWeilSheaf.frob ≠ 0 :=
  constTwist_frob_ne_zero ℚ (by norm_num)

end RT.Witnesses.AlgebraicGeometry.Perverse.Weight.Basic
