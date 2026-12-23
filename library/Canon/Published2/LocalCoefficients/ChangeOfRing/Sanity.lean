import Canon.Lemmas.Links2.LocalCoefficients.ChangeOfRing
import Canon.Published2.LocalCoefficients.ChangeOfRing
import Canon.Published2.LocalCoefficients.Relative.Sanity
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Tests for the change of the coefficient ring

* the identity of the ring and of the system induces the identity, and a composite of ring
  homomorphisms induces the composite, so that a ring homomorphism with a retraction induces an
  injection;
* for the interval relative to its end points the change of coefficients is not zero;
* the change of coefficients commutes with the maps induced by maps of pairs;
* for the extension of scalars the coefficient `a` goes to `1 ⊗ a`, and for a system of rank one
  given by units it goes to the image of `a`.
-/

namespace Published2.LocalCoefficients.ChangeOfRingTests

universe u v v' v'' w

open CategoryTheory

variable {R : Type v} {S : Type v'} {T : Type v''} [CommRing R] [CommRing S] [CommRing T]
  {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {L : LocalSystem.{u, v, w} R X}
  {M : LocalSystem.{u, v', w} S X} {N : LocalSystem.{u, v'', w} T X} {φ : R →+* S} {ψ : S →+* T}

/-- The change of coefficients carries the class of a chain to the class of its image. -/
theorem relativeChangeOfRing_mk (f : L ⟶ M ⋙ ModuleCat.restrictScalars φ) (A : Set X) {n : ℕ}
    (c : Chain L n) :
    (relativeChangeOfRing φ f A).f n (Submodule.Quotient.mk (p := chainsIn L A n) c) =
      Submodule.Quotient.mk (p := chainsIn M A n) (changeOfRing φ f n c) :=
  rfl

/-- The identity of the ring and of the system induces the identity of the homology. -/
theorem homologyChangeOfRing_id (f : L ⟶ L ⋙ ModuleCat.restrictScalars (.id R))
    (hf : ∀ x (a : L.obj x), f.app x a = a) (A : Set X) (n : ℕ) (x : relativeHomology L A n) :
    homologyChangeOfRing (.id R) f A n x = x := by
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective ((relativeChainComplex L A).homologyπ n)).1
    inferInstance x
  obtain ⟨z', h, h'⟩ := exists_homologyChangeOfRing_eq (φ := .id R) (f := f) z
  refine h'.trans (congrArg _ ?_)
  refine (ModuleCat.mono_iff_injective ((relativeChainComplex L A).iCycles n)).1 inferInstance
    (h.trans ?_)
  obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective (chainsIn L A n)
    ((relativeChainComplex L A).iCycles n z)
  rw [← hc]
  exact congrArg _ (DFinsupp.ext fun σ => hf _ (c σ))

/-- A composite of ring homomorphisms induces the composite. -/
theorem homologyChangeOfRing_comp (f : L ⟶ M ⋙ ModuleCat.restrictScalars φ)
    (g : M ⟶ N ⋙ ModuleCat.restrictScalars ψ) (h : L ⟶ N ⋙ ModuleCat.restrictScalars (ψ.comp φ))
    (hh : ∀ x (a : L.obj x), h.app x a = g.app x (f.app x a)) (A : Set X) (n : ℕ)
    (x : relativeHomology L A n) : homologyChangeOfRing (ψ.comp φ) h A n x =
      homologyChangeOfRing ψ g A n (homologyChangeOfRing φ f A n x) := by
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective ((relativeChainComplex L A).homologyπ n)).1
    inferInstance x
  obtain ⟨z₁, h₁, h₁'⟩ := exists_homologyChangeOfRing_eq (φ := φ) (f := f) z
  obtain ⟨z₂, h₂, h₂'⟩ := exists_homologyChangeOfRing_eq (φ := ψ) (f := g) z₁
  obtain ⟨z₃, h₃, h₃'⟩ := exists_homologyChangeOfRing_eq (φ := ψ.comp φ) (f := h) z
  refine h₃'.trans ((congrArg _ ?_).trans
    ((congrArg (homologyChangeOfRing ψ g A n) h₁').trans h₂').symm)
  refine (ModuleCat.mono_iff_injective ((relativeChainComplex N A).iCycles n)).1 inferInstance
    (h₃.trans (.trans ?_ h₂.symm))
  rw [h₁]
  obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective (chainsIn L A n)
    ((relativeChainComplex L A).iCycles n z)
  rw [← hc]
  exact congrArg _ (DFinsupp.ext fun σ => hh _ (c σ))

/-- If a ring homomorphism has a retraction and the map of systems has one over it, the change of
coefficients is injective. -/
theorem homologyChangeOfRing_injective {ψ : S →+* R} (hψ : ψ.comp φ = .id R)
    (f : L ⟶ M ⋙ ModuleCat.restrictScalars φ) (g : M ⟶ L ⋙ ModuleCat.restrictScalars ψ)
    (hg : ∀ x (a : L.obj x), g.app x (f.app x a) = a) (A : Set X) (n : ℕ) :
    Function.Injective (homologyChangeOfRing φ f A n) := by
  let h : L ⟶ L ⋙ ModuleCat.restrictScalars (ψ.comp φ) :=
    { app x := ModuleCat.semilinearMapAddEquiv (ψ.comp φ) (L.obj x) (L.obj x)
        { toFun := id, map_add' _ _ := rfl, map_smul' _ _ := by rw [hψ]; rfl }
      naturality _ _ _ := rfl }
  have key {θ : R →+* R} (hθ : θ = .id R) (h : L ⟶ L ⋙ ModuleCat.restrictScalars θ)
      (hh : ∀ x (a : L.obj x), h.app x a = a) (x) : homologyChangeOfRing θ h A n x = x := by
    subst hθ
    exact homologyChangeOfRing_id h hh A n x
  refine Function.LeftInverse.injective (g := homologyChangeOfRing ψ g A n) fun x => ?_
  exact (homologyChangeOfRing_comp f g h (fun x a => (hg x a).symm) A n x).symm.trans
    (key hψ h (fun _ _ => rfl) x)

/-- The change of coefficients of chains commutes with the maps induced by maps of spaces. -/
theorem map_changeOfRing {L' : LocalSystem.{u, v, w} R Y} {M' : LocalSystem.{u, v', w} S Y}
    (f : L ⟶ M ⋙ ModuleCat.restrictScalars φ) (f' : L' ⟶ M' ⋙ ModuleCat.restrictScalars φ)
    (p : C(X, Y)) (α : L ⟶ pullback p L') (β : M ⟶ pullback p M')
    (h : ∀ x (a : L.obj x), β.app x (f.app x a) = f'.app _ (α.app x a)) (n : ℕ) (c : Chain L n) :
    map p β n (changeOfRing φ f n c) = changeOfRing φ f' n (map p α n c) := by
  classical
  induction c using DFinsupp.induction with
  | h0 => simp only [map_zero]
  | ha σ a c _ _ hc =>
    rw [map_add, map_add, map_add, map_add, hc, changeOfRing_single, map_single]
    refine congrArg (· + _) ((map_single p β σ _).trans ?_)
    exact (congrArg _ (h _ a)).trans (changeOfRing_single φ f' (p.comp σ) _).symm

/-- The change of coefficients commutes with the maps induced by maps of pairs. -/
theorem homologyChangeOfRing_naturality {L' : LocalSystem.{u, v, w} R Y}
    {M' : LocalSystem.{u, v', w} S Y} (f : L ⟶ M ⋙ ModuleCat.restrictScalars φ)
    (f' : L' ⟶ M' ⋙ ModuleCat.restrictScalars φ) (p : C(X, Y)) (α : L ⟶ pullback p L')
    (β : M ⟶ pullback p M') (h : ∀ x (a : L.obj x), β.app x (f.app x a) = f'.app _ (α.app x a))
    {A : Set X} {B : Set Y} (hp : Set.MapsTo p A B) (n : ℕ) (x : relativeHomology L A n) :
    relativeHomologyMap p β hp n (homologyChangeOfRing φ f A n x) =
      homologyChangeOfRing φ f' B n (relativeHomologyMap p α hp n x) := by
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective ((relativeChainComplex L A).homologyπ n)).1
    inferInstance x
  obtain ⟨z₁, h₁, h₁'⟩ := exists_homologyChangeOfRing_eq (φ := φ) (f := f) z
  obtain ⟨z₂, h₂, h₂'⟩ := exists_homologyChangeOfRing_eq (φ := φ) (f := f')
    (HomologicalComplex.cyclesMap (relativeChainMap p α hp) n z)
  have h₃ := ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality (relativeChainMap p α hp) n) z
  have h₄ := ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality (relativeChainMap p β hp) n) z₁
  refine (congrArg (relativeHomologyMap p β hp n) h₁').trans (h₄.trans (.trans
    (congrArg ((relativeChainComplex M' B).homologyπ n) ?_)
    ((congrArg (homologyChangeOfRing φ f' B n) h₃).trans h₂').symm))
  refine (ModuleCat.mono_iff_injective ((relativeChainComplex M' B).iCycles n)).1 inferInstance
    (.trans ?_ h₂.symm)
  refine (ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (relativeChainMap p β hp) n) z₁).trans (.trans ?_
      (congrArg ((relativeChangeOfRing φ f' B).f n) (ConcreteCategory.congr_hom
        (HomologicalComplex.cyclesMap_i (relativeChainMap p α hp) n) z)).symm)
  refine (congrArg ((relativeChainMap p β hp).f n) h₁).trans ?_
  change _ = (relativeChangeOfRing φ f' B).f n
    ((relativeChainMap p α hp).f n ((relativeChainComplex L A).iCycles n z))
  obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective (chainsIn L A n)
    ((relativeChainComplex L A).iCycles n z)
  rw [← hc]
  exact congrArg (Submodule.Quotient.mk (p := chainsIn M' B n))
    (map_changeOfRing f f' p α β h n c)

open scoped ChangeOfRings in
open scoped Classical in
/-- For the extension of scalars of a system the coefficient `a` goes to `1 ⊗ a`. -/
theorem changeOfRing_extendScalars {R S : Type v} [CommRing R] [CommRing S] (φ : R →+* S)
    (L : LocalSystem.{u, v, v} R X) {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), X))
    (a : L.obj ⟨σ (stdSimplex.vertex 0)⟩) :
    changeOfRing (M := L ⋙ ModuleCat.extendScalars φ) φ
        (Functor.whiskerLeft L (ModuleCat.extendRestrictScalarsAdj φ).unit) n
        (DFinsupp.single σ a) =
      DFinsupp.single σ ((1 : S) ⊗ₜ[R,φ] a) :=
  changeOfRing_single _ _ σ a

open scoped Classical in
/-- For systems of rank one the coefficient `a` goes to its image in the second ring. -/
theorem changeOfRing_ofUnits {R S : Type v} [CommRing R] [CommRing S] (φ : R →+* S)
    {χ : FundamentalGroupoid X ⥤ SingleObj Rˣ} {χ' : FundamentalGroupoid X ⥤ SingleObj Sˣ}
    (h : ∀ {x y} (γ : x ⟶ y), (Units.val (χ'.map γ) : S) = φ (Units.val (χ.map γ))) {n : ℕ}
    (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) (a : R) :
    changeOfRing φ (ofUnitsMap φ h) n (DFinsupp.single σ a) = DFinsupp.single σ (φ a) :=
  changeOfRing_single φ (ofUnitsMap φ h) σ a

open Polynomial in
/-- The change of coefficients from `R` to the polynomial ring `R[X]`, on the homology of the
interval relative to its end points, is not zero. -/
theorem exists_homologyChangeOfRing_ne_zero [Nontrivial R] :
    ∃ (f : constant unitInterval (.of R R) ⟶
        constant unitInterval (.of R[X] R[X]) ⋙ ModuleCat.restrictScalars C)
      (x : relativeHomology (constant unitInterval (.of R R)) {0, 1} 1),
      homologyChangeOfRing C f {0, 1} 1 x ≠ 0 := by
  let f : constant unitInterval (.of R R) ⟶
      constant unitInterval (.of R[X] R[X]) ⋙ ModuleCat.restrictScalars C :=
    { app _ := ModuleCat.semilinearMapAddEquiv C (.of R R) (.of R[X] R[X]) C.toSemilinearMap
      naturality _ _ _ := rfl }
  let g : constant unitInterval (.of R[X] R[X]) ⟶
      constant unitInterval (.of R R) ⋙ ModuleCat.restrictScalars (evalRingHom 0) :=
    { app _ := ModuleCat.semilinearMapAddEquiv (evalRingHom 0) (.of R[X] R[X]) (.of R R)
        (evalRingHom 0).toSemilinearMap
      naturality _ _ _ := rfl }
  have : Nontrivial (relativeHomology (constant unitInterval (.of R R)) {0, 1} 1) :=
    not_subsingleton_iff_nontrivial.1 fun _ =>
      RelativeTests.not_isZero_interval (ModuleCat.of R R) (ModuleCat.isZero_of_subsingleton _)
  obtain ⟨x, hx⟩ := exists_ne
    (0 : relativeHomology (constant unitInterval (ModuleCat.of R R)) {0, 1} 1)
  refine ⟨f, x, fun h₀ => hx ?_⟩
  exact homologyChangeOfRing_injective (ψ := evalRingHom 0) (by ext; simp) f g
    (fun _ a => (eval_C : eval (0 : R) (C a) = a)) _ _ (h₀.trans (map_zero _).symm)

end Published2.LocalCoefficients.ChangeOfRingTests
