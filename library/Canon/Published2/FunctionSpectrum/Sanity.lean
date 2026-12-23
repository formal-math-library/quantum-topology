import Canon.Published2.FunctionSpectrum
import Canon.Published2.FunctionSpectrum.Evaluation

namespace Published2.FunctionSpectrumSanity

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

variable (E F : SSet.Spectrum.{u}) (L : SSet.{u})

theorem fst_lift_const : fst L Δ[0] ≫ lift (𝟙 L) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) =
    𝟙 (L ⊗ Δ[0]) := by
  ext : 1
  · simp
  · exact SSet.stdSimplex.ext₀

/-- A vertex of an internal hom is a map. -/
noncomputable def vertexHom (Z : SSet.{u}) : ((ihom L).obj Z) _⦋0⦌ ≃ (L ⟶ Z) where
  toFun x := lift (𝟙 L) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫
    MonoidalClosed.uncurry (SSet.yonedaEquiv.symm x)
  invFun g := SSet.yonedaEquiv (MonoidalClosed.curry (fst L Δ[0] ≫ g))
  left_inv x := by
    have h := congrArg (· ≫ MonoidalClosed.uncurry (SSet.yonedaEquiv.symm x)) (fst_lift_const L)
    refine (congrArg (fun t => SSet.yonedaEquiv (MonoidalClosed.curry t))
      ((Category.assoc _ _ _).symm.trans (h.trans (Category.id_comp _)))).trans ?_
    exact (congrArg SSet.yonedaEquiv (MonoidalClosed.curry_uncurry _)).trans
      (SSet.yonedaEquiv.apply_symm_apply x)
  right_inv g := by
    refine (congrArg (fun t => lift (𝟙 L) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫
      MonoidalClosed.uncurry t) (SSet.yonedaEquiv.symm_apply_apply _)).trans ?_
    rw [MonoidalClosed.uncurry_curry, lift_fst_assoc, Category.id_comp]

/-- A vertex of a level of `F^L` is a map from `L` to that level of `F`. -/
noncomputable def vertexEquiv (n : ℕ) : ((functionSpectrum F L).X n) _⦋0⦌ ≃ (L ⟶ F.X n) :=
  vertexHom L (F.X n)

theorem uncurry_σ {L Y Z Z' D : SSet.{u}} (g : Y ⟶ (ihom L).obj Z) (s : Z ⊗ D ⟶ Z') :
    MonoidalClosed.uncurry
      ((g ▷ D) ≫ MonoidalClosed.curry ((α_ _ _ _).inv ≫ ((ihom.ev L).app Z ▷ D) ≫ s)) =
    (α_ _ _ _).inv ≫ (MonoidalClosed.uncurry g ▷ D) ≫ s := by
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, ← MonoidalClosed.uncurry_eq]

/-- The maps of spectra from `E` to `F^L` are the compatible families of maps `L ⊗ Eₙ ⟶ Fₙ`, the
maps of spectra from `L₊ ∧ E` to `F`. -/
noncomputable def homEquiv : (E ⟶ functionSpectrum F L) ≃
    {h : ∀ n, L ⊗ E.X n ⟶ F.X n //
      (∀ n, L ◁ E.base n ≫ h n = toUnit _ ≫ F.base n) ∧
      ∀ n, L ◁ E.σ n ≫ h (n + 1) = (α_ _ _ _).inv ≫ (h n ▷ Δ[1]) ≫ F.σ n} where
  toFun f := ⟨fun n => MonoidalClosed.uncurry (f.app n),
    fun n => (MonoidalClosed.uncurry_natural_left _ _).symm.trans
      ((congrArg MonoidalClosed.uncurry (f.base n)).trans (MonoidalClosed.uncurry_curry _)),
    fun n => (MonoidalClosed.uncurry_natural_left _ _).symm.trans
      ((congrArg MonoidalClosed.uncurry (f.σ n)).trans (uncurry_σ _ _))⟩
  invFun h := ⟨fun n => MonoidalClosed.curry (h.1 n),
    fun n => (MonoidalClosed.curry_natural_left _ _).symm.trans (congrArg _ (h.2.1 n)),
    fun n => (MonoidalClosed.curry_natural_left _ _).symm.trans <|
      (congrArg MonoidalClosed.curry (h.2.2 n)).trans <| (MonoidalClosed.curry_eq_iff _ _).2 <|
        (congrArg (fun t => (α_ _ _ _).inv ≫ (t ▷ Δ[1]) ≫ F.σ n)
          (MonoidalClosed.uncurry_curry (h.1 n)).symm).trans (uncurry_σ _ _).symm⟩
  left_inv _ := SSet.Spectrum.Hom.ext (funext fun _ => MonoidalClosed.curry_uncurry _)
  right_inv _ := Subtype.ext (funext fun _ => MonoidalClosed.uncurry_curry _)

/-- The structure maps are pointwise: taking the value at a vertex is a map of spectra. -/
theorem exists_eval {F : SSet.Spectrum.{u}} {L : SSet.{u}} (v : L _⦋0⦌) :
    ∃ e : functionSpectrum F L ⟶ F,
      ∀ n, e.app n = lift (SSet.const v) (𝟙 _) ≫ (ihom.ev L).app (F.X n) :=
  ⟨functionSpectrum.eval F v, fun _ => rfl⟩

/-- The simplicial set whose simplices are the labellings of the pairs of vertices by two labels. -/
def labels : SSet.{0} where
  obj k := Fin (k.unop.len + 1) → Fin (k.unop.len + 1) → Bool
  map f := ↾fun a i j => a (f.unop.toOrderHom i) (f.unop.toOrderHom j)

/-- A spectrum with a structure map that is not constant. -/
def labelSpectrum : SSet.Spectrum.{0} where
  X _ := labels
  base _ := { app := fun _ => ↾fun _ _ _ => false }
  σ _ :=
    { app := fun _ => ↾fun p i j =>
        p.1 i j && (SSet.stdSimplex.asOrderHom p.2 i != SSet.stdSimplex.asOrderHom p.2 j) }
  σ_base _ := rfl
  σ_boundary _ := by
    ext k ⟨x, e, he⟩
    obtain ⟨a, ha⟩ : ∃ a : Fin 2, ∀ i, SSet.stdSimplex.asOrderHom e i ≠ a := by
      by_contra! h
      exact he fun i => h i
    refine funext fun i => funext fun j => ?_
    have h : SSet.stdSimplex.asOrderHom e i = SSet.stdSimplex.asOrderHom e j := by
      have := ha i
      have := ha j
      omega
    change (x i j && (SSet.stdSimplex.asOrderHom e i != SSet.stdSimplex.asOrderHom e j)) = false
    rw [h, bne_self_eq_false, Bool.and_false]

end Published2.FunctionSpectrumSanity
