import Canon.Lemmas.Links2.LocalCoefficients.Constant
import Canon.Published2.LocalCoefficients.Map

/-!
# Tests for the maps of chains with local coefficients

* the identity and the composites, so that the chains are functorial;
* the multiplication by an element of the ring on the fibres;
* the coefficients of the image of a chain under an injective map of spaces;
* the value of the chain map in each degree;
* for constant coefficients in the ring, the map of singular chains.
-/

namespace Published2.LocalCoefficients.Tests

universe u u' u'' v w

open CategoryTheory

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X] {Y : Type u'}
  [TopologicalSpace Y] {Z : Type u''} [TopologicalSpace Z] {L : LocalSystem.{u, v, w} R X}
  {M : LocalSystem.{u', v, w} R Y} {N : LocalSystem.{u'', v, w} R Z}

/-- The identity of the space and of the system gives the identity of the chains. -/
theorem map_id (φ : L ⟶ pullback (.id X) L) (hφ : ∀ x (a : L.obj x), φ.app x a = a) (n : ℕ)
    (c : Chain L n) : map (.id X) φ n c = c := by
  classical
  refine LinearMap.congr_fun (g := LinearMap.id) (DFinsupp.lhom_ext fun σ a => ?_) c
  exact (map_single _ φ σ a).trans (congrArg (DFinsupp.single σ) (hφ _ a))

/-- The multiplication by an element `r` of the ring, as a map of the system, induces the
multiplication by `r` on the chains. -/
theorem map_smul (r : R) (φ : L ⟶ pullback (.id X) L) (hφ : ∀ x (a : L.obj x), φ.app x a = r • a)
    (n : ℕ) (c : Chain L n) : map (.id X) φ n c = r • c := by
  classical
  refine LinearMap.congr_fun (g := r • (LinearMap.id : Chain L n →ₗ[R] Chain L n))
    (DFinsupp.lhom_ext fun σ a => ?_) c
  exact (map_single _ φ σ a).trans ((congrArg (DFinsupp.single σ) (hφ _ a)).trans
    (DFinsupp.single_smul ..))

/-- The map of a composite is the composite of the maps. -/
theorem map_comp (f : C(X, Y)) (g : C(Y, Z)) (φ : L ⟶ pullback f M) (ψ : M ⟶ pullback g N)
    (χ : L ⟶ pullback (g.comp f) N) (hχ : ∀ x (a : L.obj x), χ.app x a = ψ.app ⟨f x.as⟩ (φ.app x a))
    (n : ℕ) (c : Chain L n) : map (g.comp f) χ n c = map g ψ n (map f φ n c) := by
  classical
  refine LinearMap.congr_fun (g := map g ψ n ∘ₗ map f φ n) (DFinsupp.lhom_ext fun σ a => ?_) c
  refine (map_single _ χ σ a).trans (.trans ?_ (congrArg (map g ψ n) (map_single f φ σ a)).symm)
  exact (congrArg (fun b => (DFinsupp.single ((g.comp f).comp σ) b : Chain N n)) (hχ _ a)).trans
    (map_single g ψ (f.comp σ) _).symm

/-- For an injective map of spaces the coefficient of `f ∘ σ` in the image of a chain is the image
of the coefficient of `σ`. -/
theorem map_apply_comp (f : C(X, Y)) (hf : Function.Injective f) (φ : L ⟶ pullback f M) {n : ℕ}
    (c : Chain L n) (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    map f φ n c (f.comp σ) = φ.app ⟨σ (stdSimplex.vertex 0)⟩ (c σ) := by
  classical
  refine LinearMap.congr_fun (f := DFinsupp.lapply (f.comp σ) ∘ₗ map f φ n)
    (g := (φ.app ⟨σ (stdSimplex.vertex 0)⟩).hom ∘ₗ DFinsupp.lapply σ)
    (DFinsupp.lhom_ext fun τ a => ?_) c
  refine (congrArg (fun d : Chain M n => d (f.comp σ)) (map_single f φ τ a)).trans ?_
  obtain rfl | h := eq_or_ne τ σ
  · have h : (DFinsupp.single τ a : Chain L n) τ = a := DFinsupp.single_eq_same
    exact DFinsupp.single_eq_same.trans (congrArg (φ.app _) h.symm)
  · have h' : (DFinsupp.single τ a : Chain L n) σ = 0 := DFinsupp.single_eq_of_ne h.symm
    refine (DFinsupp.single_eq_of_ne fun h'' => h.symm ?_).trans
      ((congrArg (φ.app _) h').trans (_root_.map_zero (φ.app _).hom)).symm
    exact (ContinuousMap.cancel_left hf).1 h''

/-- In each degree the chain map is the map of chains. -/
theorem chainMap_f {Y : Type u} [TopologicalSpace Y] {M : LocalSystem.{u, v, w} R Y} (f : C(X, Y))
    (φ : L ⟶ pullback f M) (n : ℕ) (c : Chain L n) : (chainMap f φ).f n c = map f φ n c :=
  rfl

/-- For constant coefficients in the ring the induced map is the map of singular chains. -/
theorem trivialIso_map {Y : Type u} [TopologicalSpace Y] (f : C(X, Y)) (n : ℕ)
    (c : Chain (constant X (ModuleCat.of R R)) n) :
    (trivialIso R Y).hom.f n (map (M := constant Y (ModuleCat.of R R)) f (𝟙 _) n c) =
      ((TopCat.singularChainComplexOver R).map (TopCat.ofHom f)).f n
        ((trivialIso R X).hom.f n c) := by
  classical
  refine LinearMap.congr_fun
    (f := (trivialEquiv R Y n).toLinearMap ∘ₗ map (M := constant Y (ModuleCat.of R R)) f (𝟙 _) n)
    (g := (((TopCat.singularChainComplexOver R).map (TopCat.ofHom f)).f n).hom ∘ₗ
      (trivialEquiv R X n).toLinearMap) (DFinsupp.lhom_ext fun σ (a : R) => ?_) c
  refine (congrArg (trivialEquiv R Y n)
    (map_single (M := constant Y (ModuleCat.of R R)) f (𝟙 _) σ a)).trans
      ((trivialEquiv_single (f.comp σ) a).trans ?_)
  refine .trans ?_ (congrArg (((TopCat.singularChainComplexOver R).map (TopCat.ofHom f)).f n).hom
    (trivialEquiv_single σ a)).symm
  exact ((_root_.map_smul _ a _).trans
    (congrArg (a • ·) (LinearChain.map_pushforward R _ σ f _))).symm

end Published2.LocalCoefficients.Tests
