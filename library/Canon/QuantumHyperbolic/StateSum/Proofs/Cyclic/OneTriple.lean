/-
The state sums of two D-triangulations of one triple.
-/
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.Chain
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.HolonomyVectorChange
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.RepresentedHolonomy
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.StateSumBridge
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.VertexVectorChange
import Canon.QuantumHyperbolic.StateSum.Proofs.SmoothModel
import Canon.QuantumHyperbolic.StateSum.Proofs.Transport.Positivity
import Canon.SpineCalculus.HMoves
import Canon.Lemmas.TopManifold.Closed
import Canon.Lemmas.SpineCalculus.OrientationModel

/-!
# Two D-triangulations of one triple

The two D-triangulations give H-triangulations of one link in a smooth model of the manifold in
`Type`, and one holonomy of the class of the character with two choices of vectors at the points
gives their idealizations. H-moves carry the charge of the one to a charge of the other, and all
charges give the same sum, so the state sums agree up to a phase. For the trivial character the
holonomy is a coboundary, so the decorations have lifts, and the state sums agree up to an `N`-th
root of unity.

## Main results

* `SpineCalculus.phaseEq_stateSum`: the state sums of two D-triangulations of one triple.
* `SpineCalculus.rootEq_stateSum_of_trivial`: the same for the trivial character, without sign.
-/

noncomputable section

open Set TuraevViro QuantumHyperbolic
open scoped Manifold

universe u

namespace SpineCalculus

open Dilogarithm

variable {W : Type u} [TopologicalSpace W] {L : Set W} {x₀ : W}
  {ρ : FundamentalGroup W x₀ →* PSL2}

/-- A D-triangulation in a model, read by a holonomy whose brackets on the edges are those of the
idealization, has the decorated sum of a charge as state sum up to a phase, and the lifted sum of
that charge for every lift exactly. -/
theorem exists_full_phaseEq_stateSum [T2Space W] (T : DTriangulation W L ρ) (hL : IsTameLink L)
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) 1 M] (e : W ≃ₜ M) {o : Manifold.Orientation (𝓡 3) M}
    {μ : TopManifold.ROrientation ℤ 3 W}
    (ho : ∀ (G : GluedTetrahedra W) (hG : G.IsQuasiRegular) (t : G.Tet) (π : Equiv.Perm (Fin 4))
      (σ : C(stdSimplex ℝ (Fin 4), W)),
      (∀ x, σ x = G.tetrahedronMap t (simplexPoint hG t (stdSimplex.map π x))) →
        (o.HasLocalSign (tetPoint (isQuasiRegular_imageTriangulation G e hG) t π) barycentre 1 ↔
          AlgebraicTopology.relativeHomology.ofSimplex ℤ (univ : Set W)
            ({σ stdSimplex.barycenter}ᶜ : Set W) (subset_univ _) 3 σ =
              (μ.toFun (σ stdSimplex.barycenter)).val))
    {π : (modelHTriangulation T hL e).tri.Tet → Equiv.Perm (Fin 4)}
    (hπ : (modelHTriangulation T hL e).tri.IsPositiveNumbering o π)
    (P : PathHolonomy W) (v : W → Fin 2 → ℂ)
    (hv : ∀ t a b, a ≠ b → P.bracket v (QuantumHyperbolic.edgePath T.tri T.not_ideal t a b) =
      det2 ![0, 1] (moveVec (T.z t a b) ![0, 1]) ^ 2) (N : ℕ) [NeZero N] (hN : Odd N) :
    IsFullOn (modelHTriangulation T hL e) (P.comap e.symm) (v ∘ e.symm) ∧
      PhaseEq N (stateSum T N μ) ((holonomyDecoration (modelHTriangulation T hL e)
        (P.comap e.symm) (v ∘ e.symm) hπ).decoratedSum N (branchListing T π)
          (chargeResidue hL e T π N)) ∧
      ∀ V, (holonomyDecoration (modelHTriangulation T hL e) (P.comap e.symm)
          (v ∘ e.symm) hπ).IsLift V →
        stateSum T N μ = (holonomyDecoration (modelHTriangulation T hL e) (P.comap e.symm)
          (v ∘ e.symm) hπ).liftedSum N (branchListing T π) V (chargeResidue hL e T π N) := by
  classical
  let H := modelHTriangulation T hL e
  have hb : ∀ t a b, a ≠ b →
      (P.comap e.symm).bracket (v ∘ e.symm)
          (QuantumHyperbolic.edgePath H.tri H.quasiRegular.1 t a b) =
        det2 ![0, 1] (moveVec (T.z t a b) ![0, 1]) ^ 2 := fun t a b hab => by
    rw [← hv t a b hab]
    refine P.bracket_congr v _ _ fun s => ?_
    exact e.symm_apply_apply _
  have hD := fun t a b (hab : a ≠ b) =>
    (sqBracket_holonomyDecoration H _ _ hπ t hab).trans (hb t a b hab)
  have hpos : ∀ t, IsPositive T μ t ↔ Equiv.Perm.sign (branchListing T π t) = 1 := fun t => by
    have hsign := ho T.tri T.isQuasiRegular t (T.rank t).symm (T.simplex t) fun x => rfl
    refine hsign.symm.trans ?_
    have hπt := (isPositiveNumbering_iff H.quasiRegular).1 hπ t
    have heq : π t * branchListing T π t = (T.rank t).symm := by
      ext x
      simp [branchListing, Equiv.Perm.mul_def]
    have h := hasLocalSign_renumber H.quasiRegular hπt (branchListing T π t)
    rw [heq, mul_one] at h
    constructor
    · intro h1
      exact Units.ext (h.unique isOpen_openSimplex
        ((continuousOn_tetPoint H.quasiRegular t _).mono fun y hy l => (hy l).le)
        ((injOn_tetPoint H.quasiRegular t _).mono fun y hy l => (hy l).le) barycentre_mem h1)
    · intro h1
      rw [h1] at h
      exact h
  refine ⟨fun t a b hab h => ?_, phaseEq_stateSum_decoratedSum T hL e hD hN hpos,
    fun V hV => stateSum_eq_liftedSum T hL e hD hN hpos hV⟩
  rw [hb t a b hab, ← sq_det2_bracket T t a b ((T.rank t).symm 0)] at h
  have hfull := T.full t (T.rank t a) (T.rank t b) ((T.rank t).injective.ne hab)
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hfull
  exact pow_ne_zero 2 hfull h

/-- The state sums of two D-triangulations of one triple are equal up to a phase, and up to an
`N`-th root of unity for the trivial character. -/
theorem phaseEq_and_rootEq_stateSum [ConnectedSpace W]
    (hmoves : ∀ {M : Type} [TopologicalSpace M] [ConnectedSpace M],
      TopManifold.IsClosedManifold 3 M → TopManifold.ROrientation ℤ 3 M → ∀ {L : Set M},
        IsTameLink L → L.Nonempty → ∀ H H' : HTriangulation M L, IsHMoveConnected L H H')
    (hW : TopManifold.IsClosedManifold 3 W) (μ : TopManifold.ROrientation ℤ 3 W)
    (hL : IsTameLink L) (hne : L.Nonempty) (T T' : DTriangulation W L ρ) (N : ℕ) [NeZero N]
    (hN : Odd N) :
    PhaseEq N (stateSum T' N μ) (stateSum T N μ) ∧
      ((∀ a, ρ a = 1) → RootEq N (stateSum T' N μ) (stateSum T N μ)) := by
  have := hW.compactSpace
  have := hW.t2Space
  obtain ⟨-, -, ⟨cs⟩⟩ := TopManifold.isClosedManifold_iff_nonempty_chartedSpace.1 hW
  have : LocallyPathConnectedSpace W :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) W
  have : PathConnectedSpace W := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨M, _, ⟨e⟩⟩ : ∃ (M : Type) (_ : TopologicalSpace M), Nonempty (W ≃ₜ M) :=
    ⟨_, _, ⟨T.tri.homeo.symm⟩⟩
  have : ConnectedSpace M := e.surjective.connectedSpace e.continuous
  obtain ⟨ν, -⟩ := exists_rOrientation_transport (d := 2) e μ
  obtain ⟨_, _, o, ho⟩ := exists_smoothModel hW μ hL e
  obtain ⟨π, hπ⟩ := exists_isPositiveNumbering (o := o) (modelHTriangulation T hL e).quasiRegular
  obtain ⟨π', hπ'⟩ := exists_isPositiveNumbering (o := o) (modelHTriangulation T' hL e).quasiRegular
  obtain ⟨P, hP, hPz⟩ := exists_pathHolonomy T.tri T.not_ideal T.z T.represents
  obtain ⟨P', hP', hP'z⟩ := exists_pathHolonomy T'.tri T'.not_ideal T'.z T'.represents
  obtain ⟨c, hc⟩ := PathHolonomy.exists_gauge hP hP'
  obtain ⟨hu, hS, hlift⟩ := exists_full_phaseEq_stateSum T hL e ho hπ P (fun _ => ![0, 1])
    (fun t a b _ => by rw [PathHolonomy.bracket, hPz]) N hN
  obtain ⟨hu', hS', hlift'⟩ := exists_full_phaseEq_stateSum T' hL e ho hπ' P
    (fun x => moveVec (c x) ![0, 1])
    (fun t a b _ => by
      rw [← P.bracket_gauge c hc fun _ => ![0, 1], PathHolonomy.bracket, hP'z]) N hN
  have hconn : IsHMoveConnected (e '' L) (modelHTriangulation T hL e)
      (modelHTriangulation T' hL e) :=
    hmoves (hW.of_homeomorph e) ν (isTameLink_image_homeomorph hL e) (hne.image e) _ _
  have := e.t2Space
  have hpass := passes_of_isHMoveConnected (N := N) (P.comap e.symm) hN
    (fun H _ _ hπ hπ' _ _ hu hu' => passes_holonomyDecoration_of_setPoint hN _ hπ hπ'
      (fun _ _ _ hD hD' hy => passes_setPoint_toTetComplex hπ hN hD hD' hy) hu hu')
    hconn hπ hπ'
    (u₁ := (fun _ => ![0, 1]) ∘ e.symm) (u₂ := (fun x => moveVec (c x) ![0, 1]) ∘ e.symm)
  have hpass' := hpass hu
  obtain ⟨c', hc', h, hpassLift⟩ := hpass' hu' (branchListing T π) (branchListing T' π')
    (isListing_branchListing T hL e) (isListing_branchListing T' hL e) (chargeResidue hL e T π N)
    (isChargeMod_chargeResidue T hL e)
  refine ⟨hS'.trans ((phaseEq_decoratedSum_of_charge T' hL e hN _
    (isListing_branchListing T' hL e) hc' (isChargeMod_chargeResidue T' hL e)).trans
      (h.trans hS.symm)), fun hρ => ?_⟩
  obtain ⟨g, hg⟩ := PathHolonomy.exists_gauge_of_trivial hP hρ
  have hV := isLift_holonomyDecoration (H := modelHTriangulation T hL e) (P := P.comap e.symm)
    (u := (fun _ => ![0, 1]) ∘ e.symm) hπ (g ∘ e.symm) fun γ => hg (γ.map e.symm.continuous)
  obtain ⟨V', hV', hroot⟩ := hpassLift _ hV
  rw [hlift' V' hV', hlift _ hV]
  exact (rootEq_liftedSum_of_charge T' hL e hN _ V' (isListing_branchListing T' hL e) hc'
    (isChargeMod_chargeResidue T' hL e)).trans hroot

/-- **One triple.** If H-triangulations of a link in a closed oriented 3-manifold in `Type` are
connected by H-moves, two D-triangulations of one triple have state sums equal up to a phase. -/
theorem phaseEq_stateSum [ConnectedSpace W]
    (hmoves : ∀ {M : Type} [TopologicalSpace M] [ConnectedSpace M],
      TopManifold.IsClosedManifold 3 M → TopManifold.ROrientation ℤ 3 M → ∀ {L : Set M},
        IsTameLink L → L.Nonempty → ∀ H H' : HTriangulation M L, IsHMoveConnected L H H')
    (hW : TopManifold.IsClosedManifold 3 W) (μ : TopManifold.ROrientation ℤ 3 W)
    (hL : IsTameLink L) (hne : L.Nonempty) (T T' : DTriangulation W L ρ) (N : ℕ) [NeZero N]
    (hN : Odd N) : PhaseEq N (stateSum T' N μ) (stateSum T N μ) :=
  (phaseEq_and_rootEq_stateSum hmoves hW μ hL hne T T' N hN).1

/-- **One triple, trivial character.** Its state sums are then equal up to an `N`-th root of
unity. -/
theorem rootEq_stateSum_of_trivial [ConnectedSpace W]
    (hmoves : ∀ {M : Type} [TopologicalSpace M] [ConnectedSpace M],
      TopManifold.IsClosedManifold 3 M → TopManifold.ROrientation ℤ 3 M → ∀ {L : Set M},
        IsTameLink L → L.Nonempty → ∀ H H' : HTriangulation M L, IsHMoveConnected L H H')
    (hW : TopManifold.IsClosedManifold 3 W) (μ : TopManifold.ROrientation ℤ 3 W)
    (hL : IsTameLink L) (hne : L.Nonempty)
    (T T' : DTriangulation W L (1 : FundamentalGroup W x₀ →* PSL2)) (N : ℕ) [NeZero N]
    (hN : Odd N) : RootEq N (stateSum T' N μ) (stateSum T N μ) :=
  (phaseEq_and_rootEq_stateSum hmoves hW μ hL hne T T' N hN).2 fun _ => rfl

end SpineCalculus

end
