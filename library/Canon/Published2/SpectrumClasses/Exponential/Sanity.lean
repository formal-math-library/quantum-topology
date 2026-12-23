import Canon.Lemmas.CobordismProgram.SpectrumMaps.Evaluation
import Canon.Lemmas.Links2.FunctionSpectrum.Functor
import Canon.Published2.FunctionSpectrum.Evaluation
import Canon.Published2.SpectrumClasses.Exponential

/-!
# Tests of the exponential law

* At a vertex of `L` the map from `L` to the space of maps is the given map to `F^L` followed by the
  evaluation at the vertex.
* The constant map to `F^L` of a map `f` goes to the constant map with value `f`.
* The bijection is natural in the source and in `L`: to restrict a map to `F^L` along a map
  `h : L' ⟶ L` is to compose the map from `L` to the space of maps with `h`.
* Out of the sphere spectrum that starts in level `n`, the classes of maps to `F^L` are the homotopy
  classes of maps from `L` to the level `n` of `F`, the cohomology of `L` with coefficients in `F`.
-/

namespace Published2.SpectrumClasses.ExponentialTests

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial CobordismProgram
open HigherCat (HomotopyClass)

variable {E E' : SSet.Spectrum.{u}} {F : SSet.Spectrum.OmegaSpectrum.{u}} {L : SSet.{u}}

/-- **The value at a vertex** is the given map followed by the evaluation at the vertex. -/
theorem precomp_exponentialEquiv (v : L _⦋0⦌)
    (g : (coherentMapsSpace E (functionSpectrum F.obj L)) _⦋0⦌) :
    HomotopyClass.precomp (SSet.const v : Δ[0] ⟶ L) _ (exponentialEquiv E F L (SSet.π₀.mk g)) =
      HomotopyClass.mk (SSet.const
        ((coherentMapsSpace.map E (functionSpectrum.eval F.obj v)).app _ g)) := by
  refine congrArg HomotopyClass.mk ((SSet.const_comp _ _).trans (congrArg _ ?_))
  have hv {k : SimplexCategoryᵒᵖ} {Y : SSet.{u}} (κ : (SSet.stdSimplex.obj ⦋0⦌ : SSet.{u}).obj k)
      (y : Y.obj k) : (SSet.yonedaEquiv.symm v).app k κ = (SSet.const v : Y ⟶ L).app k y :=
    congrArg (fun t => t.app k κ) (SSet.yonedaEquiv_symm_zero v)
  have hκ {k : SimplexCategoryᵒᵖ} (κ κ' : (SSet.stdSimplex.obj ⦋0⦌ : SSet.{u}).obj k) : κ = κ' :=
    SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
  exact CoherentSpectrumMap.ext_apply
    (fun n k x κ => congrArg₂ (fun l y => ((ihom.ev L).app (F.obj.X n)).app k (l, y))
      (hv κ ((g.app n).app k (x, κ))) (congrArg (fun s => (g.app n).app k (x, s)) (hκ _ _)))
    fun n k x κ e h => congrArg₂ (fun l y => ((ihom.ev L).app (F.obj.X (n + 1))).app k (l, y))
      (hv κ ((g.homotopy n).app k (((x, κ), e), h)))
      (congrArg (fun s => (g.homotopy n).app k (((x, s), e), h)) (hκ _ _))

/-- The constant map to `F^L` at a map `f` goes to the constant map at `f`. -/
theorem exponentialEquiv_const (f : E ⟶ F.obj) :
    exponentialEquiv E F L
        (SSet.π₀.mk (coherentMapsSpace.ofHom (f ≫ functionSpectrum.const F.obj L))) =
      HomotopyClass.mk (SSet.const (coherentMapsSpace.ofHom f)) := by
  have hc (n : ℕ) {k : SimplexCategoryᵒᵖ} (l : L.obj k) (y : (F.obj.X n).obj k) :
      ((ihom.ev L).app (F.obj.X n)).app k (l, ((functionSpectrum.const F.obj L).app n).app k y) =
        y :=
    congrArg (fun t => t.app k (l, y)) (MonoidalClosed.uncurry_curry (snd L (F.obj.X n)))
  refine congrArg HomotopyClass.mk (NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _
    fun κ => CoherentSpectrumMap.ext_apply (fun n l x s => ?_) fun n l x s e h => ?_))
  · exact hc n ((SSet.yonedaEquiv.symm κ).app l s) ((f.app n).app l x)
  · exact hc (n + 1) ((SSet.yonedaEquiv.symm κ).app l s)
      ((f.app (n + 1)).app l ((E.σ n).app l (x, e)))

/-- The exponential law is natural in the source. -/
theorem exponentialEquiv_restriction (h : E ⟶ E')
    (c : Classes E' ⟨functionSpectrum F.obj L, isOmegaSpectrum_functionSpectrum L F.property⟩) :
    exponentialEquiv E F L (SSet.mapπ₀ (coherentMapsSpace.restriction h _) c) =
      HomotopyClass.postcomp L (coherentMapsSpace.restriction h F.obj)
        (exponentialEquiv E' F L c) := by
  obtain ⟨g, rfl⟩ := SSet.π₀.mk_surjective c
  exact congrArg HomotopyClass.mk (NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _
    fun κ => CoherentSpectrumMap.ext_apply (fun _ _ _ _ => rfl) fun _ _ _ _ _ _ => rfl))

/-- The exponential law is natural in `L`. -/
theorem exponentialEquiv_map {L' : SSet.{u}} (h : L' ⟶ L)
    (c : Classes E ⟨functionSpectrum F.obj L, isOmegaSpectrum_functionSpectrum L F.property⟩) :
    exponentialEquiv E F L' (SSet.mapπ₀
        (coherentMapsSpace.map E ((functionSpectrumFunctor.obj F.obj).map h.op)) c) =
      HomotopyClass.precomp h _ (exponentialEquiv E F L c) := by
  obtain ⟨g, rfl⟩ := SSet.π₀.mk_surjective c
  have hv (X : SSet.{u}) {k : SimplexCategoryᵒᵖ} (l : L'.obj k) (y : ((ihom L).obj X).obj k) :
      ((ihom.ev L').app X).app k (l, ((MonoidalClosed.pre h).app X).app k y) =
        ((ihom.ev L).app X).app k (h.app k l, y) :=
    congrArg (fun t => t.app k (l, y)) (MonoidalClosed.id_tensor_pre_app_comp_ev h X)
  have hy {k l : SimplexCategoryᵒᵖ} (κ : L'.obj k) (s : (SSet.stdSimplex.obj k.unop).obj l) :
      h.app l ((SSet.yonedaEquiv.symm κ).app l s) = (SSet.yonedaEquiv.symm (h.app k κ)).app l s :=
    congrArg (fun t => t.app l s) (SSet.yonedaEquiv_symm_comp κ h)
  refine congrArg HomotopyClass.mk (NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _
    fun κ => CoherentSpectrumMap.ext_apply (fun n l x s => ?_) fun n l x s e t => ?_))
  · exact (hv (F.obj.X n) ((SSet.yonedaEquiv.symm κ).app l s) _).trans (congrArg
      (fun m => ((ihom.ev L).app (F.obj.X n)).app l (m, _)) (hy κ s))
  · exact (hv (F.obj.X (n + 1)) ((SSet.yonedaEquiv.symm κ).app l s) _).trans (congrArg
      (fun m => ((ihom.ev L).app (F.obj.X (n + 1))).app l (m, _)) (hy κ s))

/-- **Cohomology with coefficients in `F`**: out of the sphere spectrum that starts in level `n`,
the classes of maps to `F^L` are the homotopy classes of maps from `L` to the level `n` of `F`. -/
theorem nonempty_equiv_free (n : ℕ) :
    Nonempty (Classes (FreeSpectrum.obj n)
        ⟨functionSpectrum F.obj L, isOmegaSpectrum_functionSpectrum L F.property⟩ ≃
      HomotopyClass L (F.obj.X n)) := by
  have hF (m : ℕ) : SSet.KanComplex (F.obj.X m) := (F.property m).1
  have := coherentMapsSpace.kanComplex hF (FreeSpectrum.obj n)
  obtain ⟨g, h₁, h₂⟩ := (isWeakEquivalence_evalLevel hF n).exists_homotopyInverse
  refine ⟨(exponentialEquiv _ F L).trans ⟨HomotopyClass.postcomp L (evalLevel F.obj n),
    HomotopyClass.postcomp L g, fun c => ?_, fun c => ?_⟩⟩
  · obtain ⟨k, rfl⟩ := HomotopyClass.mk_surjective c
    exact HomotopyClass.mk_comp_congr_right k h₁
  · obtain ⟨k, rfl⟩ := HomotopyClass.mk_surjective c
    exact HomotopyClass.mk_comp_congr_right k h₂

end Published2.SpectrumClasses.ExponentialTests
