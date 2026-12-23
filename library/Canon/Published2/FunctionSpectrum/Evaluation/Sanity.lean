import Canon.Published2.FunctionSpectrum.Evaluation
import Canon.Published2.FunctionSpectrum.Sanity

namespace Published2.FunctionSpectrumEvaluationSanity

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  Published2.FunctionSpectrumSanity

theorem curry_comp_ev {L Y Z : SSet.{u}} (v : L _⦋0⦌) (h : L ⊗ Y ⟶ Z) :
    MonoidalClosed.curry h ≫ lift (SSet.const v) (𝟙 _) ≫ (ihom.ev L).app Z =
      lift (SSet.const v) (𝟙 _) ≫ h := by
  conv_rhs => rw [← MonoidalClosed.uncurry_curry h, MonoidalClosed.uncurry_eq,
    lift_whiskerLeft_assoc, Category.id_comp]
  rw [comp_lift_assoc, Category.comp_id, SSet.comp_const]

/-- The value of a constant map is the constant. -/
theorem const_eval {F : SSet.Spectrum.{u}} {L : SSet.{u}} (v : L _⦋0⦌) :
    functionSpectrum.const F L ≫ functionSpectrum.eval F v = 𝟙 F :=
  SSet.Spectrum.Hom.ext (funext fun _ => (curry_comp_ev v _).trans (lift_snd _ _))

/-- The evaluation at `v` sends a map to its value at `v`. -/
theorem eval_vertex {F : SSet.Spectrum.{u}} {L : SSet.{u}} (v : L _⦋0⦌) {n : ℕ} (g : L ⟶ F.X n) :
    ((functionSpectrum.eval F v).app n).app (op ⦋0⦌) ((vertexEquiv F L n).symm g) =
      g.app (op ⦋0⦌) v := by
  have h : MonoidalClosed.curry (fst L Δ[0] ≫ g) ≫ (functionSpectrum.eval F v).app n =
      SSet.const (g.app (op ⦋0⦌) v) :=
    (curry_comp_ev v _).trans ((lift_fst_assoc _ _ _).trans (SSet.const_comp _ _))
  exact (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv h).trans (SSet.yonedaEquiv_const _))

/-- A point of `F` gives the constant map. -/
theorem const_vertex {F : SSet.Spectrum.{u}} {L : SSet.{u}} {n : ℕ} (x : (F.X n) _⦋0⦌) :
    vertexEquiv F L n (((functionSpectrum.const F L).app n).app (op ⦋0⦌) x) = SSet.const x := by
  rw [← Equiv.eq_symm_apply]
  have h : (SSet.const x : Δ[0] ⟶ F.X n) ≫ (functionSpectrum.const F L).app n =
      MonoidalClosed.curry (fst L Δ[0] ≫ SSet.const x) := by
    apply MonoidalClosed.uncurry_injective
    refine (MonoidalClosed.uncurry_natural_left _ _).trans ?_
    refine (congrArg (L ◁ SSet.const x ≫ ·) (MonoidalClosed.uncurry_curry _)).trans ?_
    rw [MonoidalClosed.uncurry_curry, whiskerLeft_snd, SSet.comp_const, SSet.comp_const]
  refine Eq.trans ?_ ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv h))
  exact congrArg _ (SSet.yonedaEquiv_const x).symm

theorem snd_lift_const (Y : SSet.{u}) :
    snd Δ[0] Y ≫ lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 Y) = 𝟙 (Δ[0] ⊗ Y) := by
  ext : 1
  · exact SSet.stdSimplex.ext₀
  · simp

/-- The functions on a point form the spectrum itself. -/
theorem eval_const (F : SSet.Spectrum.{u}) :
    functionSpectrum.eval F (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u}) _⦋0⦌) ≫
      functionSpectrum.const F Δ[0] = 𝟙 _ := by
  refine SSet.Spectrum.Hom.ext (funext fun n => MonoidalClosed.uncurry_injective ?_)
  refine (MonoidalClosed.uncurry_natural_left _ _).trans ?_
  refine (congrArg (_ ≫ ·) (MonoidalClosed.uncurry_curry _)).trans ?_
  refine (whiskerLeft_snd _ _).trans ((Category.assoc _ _ _).symm.trans ?_)
  refine (congrArg (· ≫ (ihom.ev Δ[0]).app (F.X n)) (snd_lift_const _)).trans ?_
  exact (Category.id_comp _).trans (MonoidalClosed.uncurry_id_eq_ev _ _).symm

end Published2.FunctionSpectrumEvaluationSanity
