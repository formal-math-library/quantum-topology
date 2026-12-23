import Canon.Lemmas.Links2.LocalSystem.CoveringSections
import Canon.Lemmas.Links2.LocalSystem.PathInduction
import Canon.Lemmas.Links2.LocalSystem.Transport
import Canon.Published2.LocalSystem.Transport

/-!
# Tests for parallel transport in a locally constant sheaf
-/

namespace Published2.LocalSystem.TransportTests

universe u v w

open CategoryTheory TopologicalSpace Opposite TopCat TopCat.Presheaf

section Sets

/-- The étalé space of a locally constant sheaf of sets is a covering space. -/
theorem isCoveringMap_base {X : TopCat.{v}} {F : X.Sheaf (Type v)} (hF : F.IsLocallyConstant) :
    IsCoveringMap (EtaleSpace.base (F := F.presheaf)) :=
  isCoveringMap_base_of_isLocallyConstant hF

/-- The étalé space of the presheaf represented by an open set `V` is no covering space if a path
leads out of `V`: the stalks at the points of `V` have one element, the others are empty. -/
theorem not_isCoveringMap_yoneda {X : TopCat.{v}} {V : Opens X} {x y : X} (γ : Path x y)
    (hx : x ∈ V) (hy : y ∉ V) : ¬ IsCoveringMap (EtaleSpace.base (F := yoneda.obj V)) := by
  intro h
  obtain ⟨U, hyU, s, -⟩ := Presheaf.exists_germ_eq _
    (transport h (.mk γ) (Presheaf.germ (yoneda.obj V) V x hx (𝟙 V)))
  exact hy (s.le hyU)

end Sets

section Modules

variable {X : TopCat.{u}} {k : Type u} [CommRing k] {F : X.Sheaf (ModuleCat.{u} k)}
  (hF : F.IsLocallyConstant)

/-- Parallel transport in a locally constant sheaf of modules is linear. -/
theorem exists_linearMap {x y : X} (γ : Path.Homotopic.Quotient x y) :
    ∃ φ : F.presheaf.stalk x →ₗ[k] F.presheaf.stalk y,
      ∀ g, φ g = transport (isCoveringMap_base_of_isLocallyConstant hF) γ g := by
  choose U hU A η hη using exists_isIso_germ hF
  refine pathClass_induction (V := fun x => (U x : Set X)) (fun x => (U x).isOpen)
    (fun x => ⟨x, hU x⟩) (P := fun x y γ => ∃ φ : F.presheaf.stalk x →ₗ[k] F.presheaf.stalk y,
      ∀ g, φ g = transport (isCoveringMap_base_of_isLocallyConstant hF) γ g) ?_ ?_ γ
  · rintro x y z γ δ ⟨φ, hφ⟩ ⟨ψ, hψ⟩
    refine ⟨ψ ∘ₗ φ, fun g => ?_⟩
    rw [LinearMap.comp_apply, hφ, hψ, transport_trans]
    rfl
  · intro z x y γ hγ
    have hx : x ∈ U z := by simpa using hγ 0
    have hy : y ∈ U z := by simpa using hγ 1
    have := hη z x hx
    refine ⟨(inv (η z ≫ F.presheaf.germ (U z) x hx) ≫ η z ≫ F.presheaf.germ (U z) y hy).hom,
      fun g => ?_⟩
    obtain ⟨a, rfl⟩ := (ConcreteCategory.bijective_of_isIso
      (η z ≫ F.presheaf.germ (U z) x hx)).surjective g
    have e : (η z ≫ F.presheaf.germ (U z) x hx) ≫ inv (η z ≫ F.presheaf.germ (U z) x hx) ≫
        η z ≫ F.presheaf.germ (U z) y hy = η z ≫ F.presheaf.germ (U z) y hy :=
      IsIso.hom_inv_id_assoc _ _
    exact (congrArg (fun φ => φ.hom a) e).trans
      (transport_germ (isCoveringMap_base_of_isLocallyConstant hF) (η z a) hx hy γ hγ).symm

/-- Every parallel transport of a locally constant sheaf of modules in the sense of
`TopCat.Sheaf.Transport` is the one of this file. -/
theorem map_eq_transport (T : F.Transport) {x y : X} (γ : Path.Homotopic.Quotient x y)
    (g : F.presheaf.stalk x) :
    T.map γ g = transport (isCoveringMap_base_of_isLocallyConstant hF) γ g := by
  choose U hU A η hη using exists_isIso_germ hF
  refine pathClass_induction (V := fun x => (U x : Set X)) (fun x => (U x).isOpen)
    (fun x => ⟨x, hU x⟩) (P := fun x y γ => ∀ g : F.presheaf.stalk x,
      T.map γ g = transport (isCoveringMap_base_of_isLocallyConstant hF) γ g) ?_ ?_ γ g
  · intro x y z γ δ hγ hδ g
    rw [T.map_trans, LinearMap.comp_apply, hγ, hδ, transport_trans]
    rfl
  · intro z x y γ hγ g
    have hx : x ∈ U z := by simpa using hγ 0
    have hy : y ∈ U z := by simpa using hγ 1
    have := hη z x hx
    obtain ⟨a, rfl⟩ := (ConcreteCategory.bijective_of_isIso
      (η z ≫ F.presheaf.germ (U z) x hx)).surjective g
    exact (T.map_germ (U z) (η z a) hx hy γ hγ).trans
      (transport_germ (isCoveringMap_base_of_isLocallyConstant hF) (η z a) hx hy γ hγ).symm

include hF in
/-- A locally constant sheaf of modules has a parallel transport in the sense of
`TopCat.Sheaf.Transport`. -/
theorem nonempty_transport : Nonempty F.Transport := by
  choose φ hφ using fun {x y : X} (γ : Path.Homotopic.Quotient x y) => exists_linearMap hF γ
  refine ⟨⟨φ, fun x => LinearMap.ext fun g => ?_, fun p q => LinearMap.ext fun g => ?_,
    fun U s x y hx hy γ hγ => ?_⟩⟩
  · rw [hφ, transport_refl]
    rfl
  · rw [hφ, transport_trans, LinearMap.comp_apply, hφ, hφ]
    rfl
  · rw [hφ]
    exact transport_germ (isCoveringMap_base_of_isLocallyConstant hF) s hx hy γ hγ

end Modules

section Covering

/-- Parallel transport in the sheaf of sections of a covering space is its monodromy. -/
theorem value_transport {X : TopCat.{v}} {E : Type v} [TopologicalSpace E] {p : E → X}
    (hp : IsCoveringMap p) (h : IsCoveringMap (EtaleSpace.base (F := (sections p).presheaf)))
    {x y : X} (γ : Path.Homotopic.Quotient x y) (g : (sections p).presheaf.stalk x) :
    value p y (transport h γ g) = hp.monodromy γ ⟨value p x g, apply_value x g⟩ :=
  (congrArg (fun e => valueMap p e.1) (monodromy_eq h γ g)).symm.trans (value_monodromy hp h γ _)

/-- Parallel transport once round the circle adds `1` to the value of a local inverse of
`ℝ → ℝ / ℤ`. In particular it is not the identity. -/
theorem value_transport_loop (g : circleSheaf.presheaf.stalk (0 : AddCircle (1 : ℝ))) :
    value _ _ (transport isCoveringMap_circleSheaf (.mk loop) g) = value _ _ g + 1 := by
  rw [value_transport (AddCircle.isCoveringMap_coe 1)]
  exact monodromy_loop _ _

end Covering

end Published2.LocalSystem.TransportTests
