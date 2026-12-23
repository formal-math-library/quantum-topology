import Canon.Other.Proofs.Lemmas.Topology.DeckGroup
import Canon.Other.Proofs.Manifold.Aspherical
import Canon.Other.Proofs.Lemmas.Topology.UniversalCover

/-!
# Monodromy of universal coverings

For a universal covering a class of paths is determined by where its lift ends, every point of a
fibre is such an end, and maps between coverings commute with monodromy.

## Main results

* `Canon.IsUniversalCover.eq_of_monodromy_eq`
* `Canon.IsUniversalCover.exists_monodromy_eq`
* `Canon.coe_monodromy_map`
-/

noncomputable section

open Set Topology
open scoped unitInterval

namespace Canon

variable {E X W Y : Type*} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace W]
  [TopologicalSpace Y] {p : E → X}

/-- The monodromy of a path is the end of its lift. -/
theorem coe_monodromy_mk (hp : IsCoveringMap p) {x y : X} (a : Path x y) (e : p ⁻¹' {x}) :
    (hp.monodromy (.mk a) e : E) = hp.liftPath a e (a.source.trans e.2.symm) 1 :=
  rfl

/-- Paths in the base with lifts from one point to one point are homotopic when the covering
space is simply connected. -/
theorem IsUniversalCover.eq_of_monodromy_eq (hp : IsUniversalCover p) {x y : X}
    {γ γ' : Path.Homotopic.Quotient x y} (e : p ⁻¹' {x})
    (h : hp.isCoveringMap.monodromy γ e = hp.isCoveringMap.monodromy γ' e) : γ = γ' := by
  have := hp.simplyConnectedSpace
  induction γ using Path.Homotopic.Quotient.ind with | mk a => ?_
  induction γ' using Path.Homotopic.Quotient.ind with | mk a' => ?_
  have cov := hp.isCoveringMap
  set A := cov.liftPath a e (a.source.trans e.2.symm)
  set A' := cov.liftPath a' e (a'.source.trans e.2.symm)
  have hA : p ∘ A = a := cov.liftPath_lifts ..
  have hA' : p ∘ A' = a' := cov.liftPath_lifts ..
  have he : A' 1 = A 1 := (congrArg Subtype.val h).symm
  have hy : y = p (A 1) := by rw [← a.target]; exact (congrFun hA 1).symm
  let P : Path e.1 (A 1) := ⟨A, cov.liftPath_zero .., rfl⟩
  let P' : Path e.1 (A 1) := ⟨A', cov.liftPath_zero .., he⟩
  have hh := Path.Homotopic.Quotient.eq.2
    ((SimplyConnectedSpace.paths_homotopic P P').map ⟨p, cov.continuous⟩)
  have h1 : a = (P.map cov.continuous).cast e.2.symm hy :=
    Path.ext (funext fun t => (congrFun hA t).symm)
  have h2 : a' = (P'.map cov.continuous).cast e.2.symm hy :=
    Path.ext (funext fun t => (congrFun hA' t).symm)
  rw [h1, h2, Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.mk_cast]
  exact congrArg (fun z => Path.Homotopic.Quotient.cast z e.2.symm hy) hh

/-- Every point of a fibre of a covering with path connected source is the end of the lift of a
path. -/
theorem IsUniversalCover.exists_monodromy_eq (hp : IsUniversalCover p) {x y : X}
    (e : p ⁻¹' {x}) (z : p ⁻¹' {y}) : ∃ γ, hp.isCoveringMap.monodromy γ e = z := by
  have := hp.simplyConnectedSpace
  let Γ := PathConnectedSpace.somePath e.1 z.1
  exact ⟨.mk ((Γ.map hp.isCoveringMap.continuous).cast e.2.symm z.2.symm),
    hp.isCoveringMap.monodromy_eq_of_map_eq (.mk Γ) rfl⟩

/-- In a sheet a lift is given by the inverse chart. -/
theorem coe_monodromy_of_mem_source (hp : IsCoveringMap p) {φ : OpenPartialHomeomorph E X}
    (hφ : p = φ) {x y : X} (β : Path x y) (e : p ⁻¹' {x}) (he : e.1 ∈ φ.source)
    (hβ : range β ⊆ φ.target) : (hp.monodromy (.mk β) e : E) = φ.symm y := by
  let Γ : C(I, E) := ⟨fun t => φ.symm (β t),
    φ.continuousOn_symm.comp_continuous β.continuous fun t => hβ (mem_range_self t)⟩
  have hΓ : Γ = hp.liftPath β e (β.source.trans e.2.symm) := by
    refine (hp.eq_liftPath_iff' _).2 ⟨funext fun t => ?_, ?_⟩
    · rw [hφ]; exact φ.right_inv (hβ (mem_range_self t))
    · show φ.symm (β 0) = e.1
      rw [β.source]
      exact (congrArg φ.symm ((congrFun hφ e.1).symm.trans e.2).symm).trans (φ.left_inv he)
  rw [coe_monodromy_mk, ← hΓ]
  exact congrArg φ.symm β.target

/-- A map between the sources of two coverings over a map of the bases commutes with
monodromy. -/
theorem coe_monodromy_map (hp : IsCoveringMap p) {q : W → Y} (hq : IsCoveringMap q)
    {F : E → W} (hF : Continuous F) (g : C(X, Y)) (hFg : ∀ e, q (F e) = g (p e)) {x y : X}
    (γ : Path.Homotopic.Quotient x y) (e : p ⁻¹' {x}) :
    (hq.monodromy (γ.map g) ⟨F e, (hFg e.1).trans (congrArg g e.2)⟩ : W) =
      F (hp.monodromy γ e) := by
  induction γ using Path.Homotopic.Quotient.ind with | mk a => ?_
  let Γ : C(I, W) := ⟨fun t => F (hp.liftPath a e (a.source.trans e.2.symm) t), by fun_prop⟩
  have hΓ : Γ = hq.liftPath (a.map g.continuous) (F e)
      ((a.map g.continuous).source.trans ((hFg e.1).trans (congrArg g e.2)).symm) := by
    refine (hq.eq_liftPath_iff' _).2 ⟨funext fun t => ?_, ?_⟩
    · exact (hFg _).trans (congrArg g (congrFun (hp.liftPath_lifts ..) t))
    · exact congrArg F (hp.liftPath_zero ..)
  rw [← Path.Homotopic.Quotient.mk_map, coe_monodromy_mk, ← hΓ]
  rfl

/-- Monodromy commutes with the group of a quotient covering. -/
theorem coe_monodromy_smul {G : Type*} [Group G] [MulAction G E] (hp : IsQuotientCoveringMap p G)
    {x y : X} (γ : Path.Homotopic.Quotient x y) (g : G) (e : p ⁻¹' {x}) :
    (hp.isCoveringMap.monodromy γ ⟨g • e.1, (hp.map_smul g).trans e.2⟩ : E) =
      g • (hp.isCoveringMap.monodromy γ e : E) :=
  congrArg Subtype.val (hp.monodromy_toPermFiber (g := g) (γ := γ) (e := e))

end Canon
