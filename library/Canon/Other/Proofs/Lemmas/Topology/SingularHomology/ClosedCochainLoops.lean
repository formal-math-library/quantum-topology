import Canon.Other.Proofs.Lemmas.Manifold.Hurewicz
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.RelativeVanishing

/-!
# Closed one-cochains and loops

A closed one-cochain adds up along concatenations of paths and depends only on their homotopy
classes, so it gives a homomorphism of the fundamental group to the real numbers. On a path
connected space every such homomorphism comes from a closed cochain.

## Main results

* `Canon.IsClosedOn.exists_loopHom`
* `Canon.exists_isClosedOn_eq_loopHom`
-/

noncomputable section

open CategoryTheory Set
open scoped unitInterval

namespace Canon

variable {X : Type} [TopologicalSpace X] {u : SingularSimplex X 1 → ℝ}

namespace IsClosedOn

/-- A closed cochain takes the value zero on chains that are zero modulo boundaries. -/
theorem evalChain_eq_zero_of_pOpcycles (hu : IsClosedOn u univ) {z : singularChains X 1}
    (hz : (singularChainComplex X).pOpcycles 1 z = 0) : evalChain u z = 0 := by
  have key : ∀ j, j = 2 → (∃ w, (singularChainComplex X).d j 1 w = z) →
      ∃ w, singularBoundary X 1 w = z := by
    rintro j rfl ⟨w, hw⟩
    exact ⟨w, hw⟩
  obtain ⟨w, rfl⟩ := key _ (ChainComplex.prev ℕ 1)
    ((ShortComplex.moduleCat_pOpcycles_eq_zero_iff ((singularChainComplex X).sc 1) z).1 hz)
  exact hu w (by rw [chainsWithin_univ]; exact AddSubgroup.mem_top _)

/-- A closed cochain is additive on paths. -/
theorem apply_trans (hu : IsClosedOn u univ) {a b c : X} (p : Path a b) (q : Path b c) :
    u (Hurewicz.pathSimplex (p.trans q)) =
      u (Hurewicz.pathSimplex p) + u (Hurewicz.pathSimplex q) := by
  have h := hu.evalChain_eq_zero_of_pOpcycles
    (z := SingularSimplex.toChain (n := 1) (Hurewicz.pathSimplex (p.trans q)) -
      SingularSimplex.toChain (n := 1) (Hurewicz.pathSimplex p) -
      SingularSimplex.toChain (n := 1) (Hurewicz.pathSimplex q)) (by
      rw [map_sub, map_sub, sub_sub, sub_eq_zero]
      exact Hurewicz.pathClass_trans p q)
  rw [map_sub, map_sub, evalChain_toChain, evalChain_toChain, evalChain_toChain] at h
  linarith

/-- A closed cochain takes the same value on homotopic paths. -/
theorem apply_homotopic (hu : IsClosedOn u univ) {a b : X} {p q : Path a b} (h : p.Homotopic q) :
    u (Hurewicz.pathSimplex p) = u (Hurewicz.pathSimplex q) := by
  have h' := hu.evalChain_eq_zero_of_pOpcycles
    (z := SingularSimplex.toChain (n := 1) (Hurewicz.pathSimplex p) -
      SingularSimplex.toChain (n := 1) (Hurewicz.pathSimplex q)) (by
      rw [map_sub, sub_eq_zero]
      exact Hurewicz.pathClass_homotopic h)
  rw [map_sub, evalChain_toChain, evalChain_toChain] at h'
  linarith

/-- A closed cochain takes the value zero on a constant path. -/
theorem apply_refl (hu : IsClosedOn u univ) (a : X) :
    u (Hurewicz.pathSimplex (Path.refl a)) = 0 := by
  have h := hu.apply_trans (Path.refl a) (Path.refl a)
  rw [hu.apply_homotopic ⟨(Path.Homotopy.reflTrans (Path.refl a))⟩] at h
  linarith

/-- A closed cochain does not see a change of base point of a loop. -/
theorem apply_trans_symm (hu : IsClosedOn u univ) {x y : X} (c : Path x y) (l : Path y y) :
    u (Hurewicz.pathSimplex ((c.trans l).trans c.symm)) = u (Hurewicz.pathSimplex l) := by
  have h := hu.apply_trans c c.symm
  rw [← hu.apply_homotopic ⟨Path.Homotopy.reflTransSymm c⟩, hu.apply_refl] at h
  rw [hu.apply_trans, hu.apply_trans]
  linarith

/-- A closed cochain is a homomorphism on loops. -/
theorem exists_loopHom (hu : IsClosedOn u univ) (x : X) :
    ∃ Q : FundamentalGroup X x →* Multiplicative ℝ, ∀ p : Path x x,
      (Q (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))).toAdd =
        u (Hurewicz.pathSimplex p) :=
  ⟨MonoidHom.mk' (fun γ : FundamentalGroup X x => Multiplicative.ofAdd
      (Quotient.liftOn γ (fun p => u (Hurewicz.pathSimplex p)) fun _ _ h => hu.apply_homotopic h))
    fun γ δ => Quotient.inductionOn₂ γ δ fun p q => Multiplicative.toAdd.injective
      ((hu.apply_trans q p).trans (add_comm _ _)), fun _ => rfl⟩

/-- A closed cochain takes the value zero on a loop that factors through a simply connected
space. -/
theorem apply_map_eq_zero (hu : IsClosedOn u univ) {D : Type} [TopologicalSpace D]
    [SimplyConnectedSpace D] (f : C(D, X)) {d : D} (p : Path d d) :
    u (Hurewicz.pathSimplex (p.map f.continuous)) = 0 :=
  (hu.apply_homotopic ((SimplyConnectedSpace.paths_homotopic p (Path.refl d)).map f)).trans
    (hu.apply_refl (f d))

end IsClosedOn

/-- On a path connected space a homomorphism of the fundamental group is taken on loops by a
closed cochain. -/
theorem exists_isClosedOn_eq_loopHom [PathConnectedSpace X] (x : X)
    (Q : FundamentalGroup X x →* Multiplicative ℝ) :
    ∃ u : SingularSimplex X 1 → ℝ, IsClosedOn u univ ∧ ∀ p : Path x x,
      u (Hurewicz.pathSimplex p) =
        (Q (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))).toAdd := by
  let Ψ : AbelianizedFundamentalGroup X x →+ ℝ := MonoidHom.toAdditiveLeft (Abelianization.lift Q)
  let v : SingularSimplex X 1 → ℝ := fun e =>
    Ψ ((Hurewicz.fromChains x).hom (Hurewicz.chain e))
  have hv : ∀ z, evalChain v z = Ψ ((Hurewicz.fromChains x).hom z) :=
    DFunLike.congr_fun (singularChains_addHom_ext
      (g := Ψ.comp (Hurewicz.fromChains x).hom.toAddMonoidHom) fun e => evalChain_toChain v e)
  refine ⟨v, fun w _ => ?_, fun p => ?_⟩
  · rw [hv]
    exact (congrArg Ψ (congrArg (fun g => g.hom w) (Hurewicz.d_fromChains x))).trans (map_zero Ψ)
  · show Ψ ((Hurewicz.fromChains x).hom (Hurewicz.chain (Hurewicz.pathSimplex p))) = _
    have e : (Hurewicz.pathSimplex p).comp
        (stdSimplexHomeomorphUnitInterval.symm : C(I, stdSimplex ℝ (Fin 2))) =
          p.toContinuousMap := by
      ext t; simp [Hurewicz.pathSimplex]
    rw [Hurewicz.fromChains_chain, e, Hurewicz.closeUpMap_path, Hurewicz.closeUp_loop]
    rfl

end Canon
