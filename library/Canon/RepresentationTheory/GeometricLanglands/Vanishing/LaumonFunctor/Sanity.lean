import Canon.RepresentationTheory.GeometricLanglands.Vanishing.LaumonFunctor
import Canon.AlgebraicGeometry.Perverse.FourierDeligne.Sanity

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open CategoryTheory.ShriekSheafFormalism

noncomputable section

namespace AlgebraicGeometry.Laumon

/-- Over a point, with `Q̃ = 𝔽₂`, `ev = id`, `W = 𝟭` and relative dimension `1`, the functor sends
the constant sheaf to the Artin–Schreier sheaf shifted by one: `W̃(ℚ_ℓ) = L_ψ[1]`.
Catalogue: rt-con-functor-w-coh-n-d-d-via-laumon-s-stack-q. -/
theorem whittakerCohLift_unit_point :
    (whittakerCohLift model (𝟭 (model.D Unit)) (↾fun _ : Fin 2 => ()) (𝟙 (Fin 2)) psiSheaf 1).obj
      (𝟙_ (model.D Unit)) = (⟨(Multiplicative.ofAdd (-1), psi)⟩ : model.D (Fin 2)) := by
  refine Discrete.ext (Prod.ext ?_ (funext fun q => ?_))
  · show Multiplicative.ofAdd (-(1 : ℤ)) * 1 * 1 = Multiplicative.ofAdd (-1)
    simp only [mul_one]
  · show (1 : ℚ) * psi q = psi q
    exact one_mul _

/-- The trace-function formula (`W = 𝟭`): `W̃(K)` sits in degree `deg K − d` and has trace
function `q ↦ tr(K, φ q) · ψ(ev q)`.
Catalogue: rt-con-functor-w-coh-n-d-d-via-laumon-s-stack-q. -/
theorem whittakerCohLift_model_obj {Y Q : Type} (φ : Q ⟶ Y) (ev : Q ⟶ Fin 2) (d : ℤ)
    (K : model.D Y) :
    (whittakerCohLift model (𝟭 _) φ ev psiSheaf d).obj K =
      (⟨(Multiplicative.ofAdd (-d) * K.as.1, fun q => K.as.2 (φ q) * psi (ev q))⟩ :
        model.D Q) := by
  refine Discrete.ext (Prod.ext ?_ rfl)
  show Multiplicative.ofAdd (-d) * K.as.1 * 1 = Multiplicative.ofAdd (-d) * K.as.1
  exact mul_one _

/-- In every formalism, over the fibre `ev = 0` the Artin–Schreier twist is trivial:
if `ev` factors through the zero section `pt → 𝔸^1`, then `W̃(K) ≅ φ^*(W K)[d]`.
Catalogue: rt-con-functor-w-coh-n-d-d-via-laumon-s-stack-q. -/
theorem whittakerCohLift_obj_iso_of_ev_zero {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (F : ShriekSheafFormalism C) {CohN Coh₁ Qt A : C} [AddMonObj A] (W : F.D CohN ⥤ F.D Coh₁)
    (φ : Qt ⟶ Coh₁) (L : F.NontrivialCharacterSheaf A) (d : ℤ) (K : F.D CohN) :
    Nonempty ((whittakerCohLift F W φ (toUnit Qt ≫ AddMonObj.zero) L d).obj K ≅
      ((F.pull φ).obj (W.obj K))⟦d⟧) :=
  ⟨whiskerLeftIso _ ((F.pullComp _ _).app L.obj ≪≫ (F.pull (toUnit Qt)).mapIso L.zeroIso ≪≫
    (Functor.Monoidal.εIso (F.pull (toUnit Qt))).symm) ≪≫ ρ_ _⟩

end AlgebraicGeometry.Laumon
