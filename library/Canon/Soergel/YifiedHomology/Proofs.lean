import Canon.Lemmas.Braid.GammaGroup.CycleBraid
import Canon.Lemmas.Soergel.Yified.BasepointSplit
import Canon.Lemmas.Soergel.Yified.Components
import Canon.Lemmas.Soergel.Yified.ReducedInvariance
import Canon.Lemmas.Soergel.Yified.Reduction
import Canon.Lemmas.Soergel.Yified.Structure
import Canon.Lemmas.Soergel.Yified.TautologicalBasepoint
import Canon.Lemmas.Soergel.Yified.TautologicalInvariance
import Canon.Lemmas.Soergel.Yified.TautologicalNotDescend
import Canon.Lemmas.Soergel.Yified.TautologicalQuotient
import Canon.Lemmas.Soergel.Yified.XIdentification
import Canon.Soergel.YifiedHomology.Statements

/-!
# y-ified Khovanov–Rozansky homology and its tautological operators

The strict y-ification of the Rouquier complex of a braid word computes a homology with actions of
the variables, of the deformation parameters and of the exterior generators, one of each for every
component, and all of it depends only on the isotopy class of the labelled closure. For a knot
the tautological operators act on it, descend to reduced homology, and are invariants as well.

## Main results

* `Soergel.yified_homology_invariant_proved`.
* `Soergel.tautological_operators_proved`.
-/

open scoped Manifold TensorProduct

noncomputable section

namespace Soergel

open BimoduleComplex TwistedAction

section Invariance

attribute [local instance] polyTensorAddCommGroup

/-- Proof of `Soergel.yified_homology_invariant`.

Route: the obstruction theory of Gorsky and Hogancamp. Rouquier's homotopy equivalences
between words of one braid lift to y-ifications by `Soergel.BimoduleComplex.exists_yHtpyEquiv`, as
models of one braid have no maps of negative homological degree
(`Soergel.BimoduleComplex.negHomTrivial_of_htpyEquiv`), and give isomorphisms of homology by
`Soergel.TwistedAction.exists_labelledEquiv_of_htpyEquiv`; curvature, reduction and uniqueness
are `Soergel.rouquierAction_yification_spec` and `Soergel.TwistedAction.exists_yifiedReduction`.
The cited Markov theorem is `Braid.lMarkovEquiv_of_isotopic_closedBraids`, used for labelled
closures through `Braid.rel_of_lMarkovEquiv`; the cited invariance of triply graded homology
under its moves is proved here with the variables `y`, as departures: conjugation as
`Soergel.yifiedRel_comm`, a trace on the external product of the two halves, and stabilisation as
`Soergel.yifiedRel_stabilisation`, a retraction of the Koszul cochains of a model of the new
word. The variables and exterior generators of one component act alike by
`Soergel.labelledTheta_apply_perm` and `Soergel.TwistedAction.labelledX_apply_perm`. On triply
graded homology the actions of `x` and `θ` follow the same moves, as `Soergel.TotalRel`. -/
theorem yified_homology_invariant_proved :
    ∀ (k : Type) [CommRing k] (m n : ℕ) (β : List (Fin (n - 1) × Bool)) (f : Fin m → Fin n)
      (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m),
      Braid.IsLabelledClosure β f L →
      let T := rouquierAction k n β
      let M := rouquierEH k n β
      let w := Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk β))
      let D := T.yifiedDifferential
      (T.yification.D ∘ₗ T.yification.D = ∑ i : Fin n,
          LinearMap.rTensor M.carrier
              (LinearMap.mulLeft k (MvPolynomial.X (w i) : MvPolynomial (Fin n) k)) ∘ₗ
            LinearMap.lTensor (MvPolynomial (Fin n) k) (M.xl (w i) - M.xr i) ∧
        (∀ v : M.carrier, ∀ p : MvPolynomial (Fin n) k,
          (TensorProduct.lid k M.carrier) (LinearMap.rTensor M.carrier
              (MvPolynomial.aeval fun _ : Fin n => (0 : k)).toLinearMap
              (T.yification.D (p ⊗ₜ[k] v))) =
            MvPolynomial.aeval (fun _ : Fin n => (0 : k)) p • M.d v) ∧
        ∀ Y : Yification M w⁻¹, T.yification.HomotopyEquivalent Y) ∧
      D ∘ₗ D = 0 ∧
      (∀ i c, w⁻¹.SameCycle (f c) i → T.xAct i = T.xAct (f c) ∧
        T.thetaAct i = T.thetaAct (f c) ∧
        T.yAct (Quotient.mk _ i) = T.yAct (Quotient.mk _ (f c))) ∧
      (DirectSum.IsInternal (fun d : ℤ × ℤ × ℤ => T.homologyPiece d.1 d.2.1 d.2.2) ∧
        ∀ i i' c c', Commute (T.xAct i) (T.xAct i') ∧ Commute (T.xAct i) (T.yAct c) ∧
          Commute (T.xAct i) (T.thetaAct i') ∧ Commute (T.yAct c) (T.yAct c') ∧
          Commute (T.yAct c) (T.thetaAct i) ∧
          T.thetaAct i * T.thetaAct i' = -(T.thetaAct i' * T.thetaAct i) ∧
          T.thetaAct i * T.thetaAct i = 0 ∧
          ∀ a j b : ℤ, ∀ z ∈ T.homologyPiece a j b,
            T.xAct i z ∈ T.homologyPiece (a + 2) j b ∧
            T.yAct c z ∈ T.homologyPiece (a - 2) j (b + 2) ∧
            T.thetaAct i z ∈ T.homologyPiece (a - 2) (j + 1) b) ∧
      (∀ (n' : ℕ) (β' : List (Fin (n' - 1) × Bool)) (f' : Fin m → Fin n'),
        Braid.IsLabelledClosure β' f' L →
        let T' := rouquierAction k n' β'
        let M' := rouquierEH k n' β'
        let Z := LinearMap.ker (M.hochschildDifferential Finset.univ)
        let Z' := LinearMap.ker (M'.hochschildDifferential Finset.univ)
        let B := (LinearMap.range (M.hochschildDifferential Finset.univ)).submoduleOf Z
        let B' := (LinearMap.range (M'.hochschildDifferential Finset.univ)).submoduleOf Z'
        ∃ (Δa Δj Δb : ℤ) (e : T.YifiedHomology ≃ₗ[k] T'.YifiedHomology)
          (e₀ : (↥Z ⧸ B) ≃ₗ[k] (↥Z' ⧸ B')),
          (∀ c z, e (T.xAct (f c) z) = T'.xAct (f' c) (e z) ∧
            e (T.yAct (Quotient.mk _ (f c)) z) = T'.yAct (Quotient.mk _ (f' c)) (e z) ∧
            e (T.thetaAct (f c) z) = T'.thetaAct (f' c) (e z)) ∧
          (∀ c (z : ↥Z) (z' : ↥Z'), e₀ (B.mkQ z) = B'.mkQ z' → ∃ (u v : ↥Z) (u' v' : ↥Z'),
            (u.1 = TwistedAction.hochschildX M Finset.univ (f c) z.1 ∧
              u'.1 = TwistedAction.hochschildX M' Finset.univ (f' c) z'.1 ∧
              e₀ (B.mkQ u) = B'.mkQ u') ∧
            v.1 = M.hochschildWedge Finset.univ (f c) z.1 ∧
              v'.1 = M'.hochschildWedge Finset.univ (f' c) z'.1 ∧ e₀ (B.mkQ v) = B'.mkQ v') ∧
          ∀ a j b : ℤ, (T.homologyPiece a j b).map e.toLinearMap =
              T'.homologyPiece (a + Δa) (j + Δj) (b + Δb) ∧
            Nonempty (HHH M a j b ≃ₗ[k] HHH M' (a + Δa) (j + Δj) (b + Δb)) ∧
            (((M.hochschildPiece Finset.univ a j b).submoduleOf Z).map B.mkQ).map e₀.toLinearMap =
              ((M'.hochschildPiece Finset.univ (a + Δa) (j + Δj) (b + Δb)).submoduleOf Z').map
                B'.mkQ) ∧
      (∀ a j b : ℤ, ∀ z ∈ T.yifiedComplexPiece a j b, D z ∈ T.yifiedComplexPiece a j (b + 1)) ∧
      (let d := M.hochschildDifferential Finset.univ
        let P := M.hochschildPiece Finset.univ
        (∃ π : T.YifiedComplex →ₗ[k] M.HochschildTotal Finset.univ,
          Function.Surjective π ∧ π ∘ₗ D = d ∘ₗ π ∧
          LinearMap.ker π = (⨆ c, LinearMap.range
            ((LinearMap.rTensor (M.HochschildTotal Finset.univ)
              (LinearMap.mulLeft k (MvPolynomial.X c :
                MvPolynomial (Quotient (Equiv.Perm.SameCycle.setoid w⁻¹)) k))) :
                Module.End k T.YifiedComplex)) ∧
          (∀ i, π ∘ₗ LinearMap.lTensor _ (TwistedAction.hochschildX M Finset.univ i) =
              TwistedAction.hochschildX M Finset.univ i ∘ₗ π ∧
            π ∘ₗ LinearMap.lTensor _ (M.hochschildWedge Finset.univ i) =
              M.hochschildWedge Finset.univ i ∘ₗ π) ∧
          ∀ a j b : ℤ, (T.yifiedComplexPiece a j b).map π = P a j b) ∧
        ∀ a j b : ℤ, Nonempty (M.hochschildCohomology a j b ≃ₗ[k] ↥(P a j b)) ∧
          Nonempty (HHH M a j b ≃ₗ[k] (↥(LinearMap.ker d ⊓ P a j b) ⧸
            ((P a j (b - 1)).map d).submoduleOf (LinearMap.ker d ⊓ P a j b)))) ∧
      IsLinkHomology k L (fun a j b => HHH M a j b) := by
  intro k _ m n β f L hL T M w D
  obtain ⟨C, hC, hCL⟩ := hL
  have hθ : ∀ i, T.thetaAct (w⁻¹ i) = T.thetaAct i := fun i => by
    classical
    exact labelledTheta_apply_perm k β (Quotient.mk _) i
  have hx : ∀ i, T.xAct (w⁻¹ i) = T.xAct i := fun i => T.labelledX_apply_perm (Quotient.mk _) i
  refine ⟨rouquierAction_yification_spec k n β, T.yifiedDifferential_comp_self,
    fun i c h => ⟨eq_of_sameCycle hx h, eq_of_sameCycle hθ h,
      congrArg T.yAct (Quotient.sound (Equiv.Perm.SameCycle.symm h))⟩,
    ⟨T.isInternal_homologyPiece, fun i i' c c' => T.homology_relations i i' c c'⟩,
    fun n' β' f' hL' => ?_, fun _ _ _ _ hz => T.yifiedDifferential_mem hz,
    ⟨T.exists_yifiedReduction,
      fun a j b => ⟨⟨M.hochschildCohomologyEquivPiece a j b⟩, M.nonempty_HHH_equiv_piece a j b⟩⟩,
    ⟨n, β, 0, 0, 0, ⟨β, C, rfl, ⟨f, hC⟩, hCL⟩, fun a j b => ⟨by rw [add_zero, add_zero, add_zero]⟩⟩⟩
  intro T' M' Z Z' B B'
  obtain ⟨C', hC', hC'L⟩ := hL'
  obtain ⟨lab, ε, hlab, hf, hε, hεf⟩ := exists_componentEquiv hC
  obtain ⟨lab', ε', hlab', hf', hε', hεf'⟩ := exists_componentEquiv hC'
  obtain ⟨Δa, Δj, Δb, e, hp, hy, hi, -, hH, e₀, hp₀, hi₀, -⟩ :=
    yifiedRel_of_isLabelledClosure k hC hC' (hCL.trans hC'L.symm) hlab hf hlab' hf'
  have hrel := T.exists_relabelEquiv lab ε
  rw [hε] at hrel
  obtain ⟨r, hrp, -, hry, hr⟩ := hrel
  have hrel' := T'.exists_relabelEquiv lab' ε'
  rw [hε'] at hrel'
  obtain ⟨r', hrp', -, hry', hr'⟩ := hrel'
  let g : T.YifiedHomology ≃ₗ[k] T'.YifiedHomology := r.symm.trans (e.trans r')
  have hθ' : ∀ i, T'.thetaAct ((Braid.BraidGroup.toPerm n'
      (Braid.BraidGroup.mk n' (FreeGroup.mk β')))⁻¹ i) = T'.thetaAct i := fun i => by
    classical
    exact labelledTheta_apply_perm k β' (Quotient.mk _) i
  have hx' : ∀ i, T'.xAct ((Braid.BraidGroup.toPerm n'
      (Braid.BraidGroup.mk n' (FreeGroup.mk β')))⁻¹ i) = T'.xAct i :=
    fun i => T'.labelledX_apply_perm (Quotient.mk _) i
  refine ⟨Δa, Δj, Δb, g, e₀, fun c => ?_, fun c z z' hz => ?_,
    fun a j b => ⟨?_, hH a j b, hp₀ a j b⟩⟩
  · obtain ⟨i', hl, hex, het⟩ := hi (f c)
    simp only at hl
    rw [hf] at hl
    have hcyc : (Braid.BraidGroup.toPerm n'
        (Braid.BraidGroup.mk n' (FreeGroup.mk β')))⁻¹.SameCycle (f' c) i' :=
      Quotient.exact ((hεf' c).symm.trans ((congrArg ε' hl).trans (congrFun hε' i')))
    have gx : g.toLinearMap ∘ₗ T.xAct (f c) = T'.xAct i' ∘ₗ g.toLinearMap :=
      intertwine_trans k r.symm (e.trans r') (intertwine_symm k r (hr (f c)).1)
        (intertwine_trans k e r' hex (hr' i').1)
    have gt : g.toLinearMap ∘ₗ T.thetaAct (f c) = T'.thetaAct i' ∘ₗ g.toLinearMap :=
      intertwine_trans k r.symm (e.trans r') (intertwine_symm k r (hr (f c)).2)
        (intertwine_trans k e r' het (hr' i').2)
    have gy : g.toLinearMap ∘ₗ T.yAct (ε c) = T'.yAct (ε' c) ∘ₗ g.toLinearMap :=
      intertwine_trans k r.symm (e.trans r') (intertwine_symm k r (hry c))
        (intertwine_trans k e r' (hy c) (hry' c))
    rw [eq_of_sameCycle hx' hcyc] at gx
    rw [eq_of_sameCycle hθ' hcyc] at gt
    rw [hεf, hεf'] at gy
    exact fun z => ⟨LinearMap.congr_fun gx z, LinearMap.congr_fun gy z, LinearMap.congr_fun gt z⟩
  · obtain ⟨i', hl, gx, gt⟩ := hi₀ (f c)
    simp only at hl
    rw [hf] at hl
    have hcyc : (Braid.BraidGroup.toPerm n'
        (Braid.BraidGroup.mk n' (FreeGroup.mk β')))⁻¹.SameCycle (f' c) i' :=
      Quotient.exact ((hεf' c).symm.trans ((congrArg ε' hl).trans (congrFun hε' i')))
    rw [eq_of_sameCycle T'.totalX_apply_perm hcyc] at gx
    rw [eq_of_sameCycle (totalTheta_apply_perm k β') hcyc] at gt
    have hmem : ∀ {N : ℕ} {K : BimoduleComplex k N}
        {P : Module.End k (K.HochschildTotal Finset.univ)},
        Commute (K.hochschildDifferential Finset.univ) P →
        ∀ v ∈ LinearMap.ker (K.hochschildDifferential Finset.univ),
          P v ∈ LinearMap.ker (K.hochschildDifferential Finset.univ) := fun h v hv => by
      rw [LinearMap.mem_ker, ← Module.End.mul_apply, h.eq, Module.End.mul_apply,
        LinearMap.mem_ker.mp hv, map_zero]
    exact ⟨⟨_, hmem (commute_X_hochschildD M Finset.univ (f c)).symm _ z.2⟩,
      ⟨_, hmem (M.commute_hochschildDifferential_wedge (f c)) _ z.2⟩,
      ⟨_, hmem (commute_X_hochschildD M' Finset.univ (f' c)).symm _ z'.2⟩,
      ⟨_, hmem (M'.commute_hochschildDifferential_wedge (f' c)) _ z'.2⟩,
      ⟨rfl, rfl, (LinearMap.congr_fun gx (B.mkQ z)).trans (congrArg (M'.totalX (f' c)) hz)⟩,
      rfl, rfl, (LinearMap.congr_fun gt (B.mkQ z)).trans (congrArg (M'.totalTheta (f' c)) hz)⟩
  · show (T.labelledPiece (Quotient.mk _) a j b).map g.toLinearMap =
      T'.labelledPiece (Quotient.mk _) (a + Δa) (j + Δj) (b + Δb)
    have h : (T.labelledPiece (Quotient.mk _) a j b).map r.symm.toLinearMap =
        T.labelledPiece lab a j b := by
      rw [← hrp, ← Submodule.map_comp, ← LinearEquiv.coe_trans, LinearEquiv.self_trans_symm,
        LinearEquiv.refl_toLinearMap, Submodule.map_id]
    calc _ = ((((T.labelledPiece (Quotient.mk _) a j b).map r.symm.toLinearMap).map
          e.toLinearMap).map r'.toLinearMap) := by
          rw [← Submodule.map_comp, ← Submodule.map_comp]
          rfl
      _ = _ := by rw [h, hp, hrp']

end Invariance

/-- Proof of `Soergel.tautological_operators`.

Route: the construction of Gorsky, Hogancamp and Mellit from the twisted action of the Rouquier
complex, whose operators commute with the strict differential by
`Soergel.TwistedAction.commute_tautological_D`. That they are natural, which the source takes
from the uniqueness of lifts to y-ifications, is
`Soergel.TwistedAction.exists_tautologicalEquiv_of_htpyEquiv`. The cited Markov invariance is
`Soergel.tautologicalRel_of_isClosure`, with the moves `Soergel.tautologicalRel_comm` and
`Soergel.tautologicalRel_stabilisation`; as departures, the first compares the correction terms
on the external product of the two halves, and the second retracts the Koszul cochains of a model
of the stabilised word. The cited splitting off of the exterior generator is
`Soergel.TwistedAction.exists_basepointHomologyEquiv_prod`, and
`Soergel.exists_quotientEquiv_basepointHomology_rouquier` identifies the quotient by `x` and `y`;
as a departure, both variables are shown regular by commutators equal to one with locally
nilpotent operators. The reduced operators are transported by
`Soergel.exists_reducedEquiv_of_tautologicalRel`. That the permutation of a knot is one cycle is
`Braid.IsClosure.sameCycle_toPerm`. -/
theorem tautological_operators_proved :
    (∀ (n : ℕ) (β : List (Fin (n - 1) × Bool)) (l : ℕ), 1 ≤ l →
      let T := rouquierAction ℚ n β
      let M := rouquierEH ℚ n β
      let w := Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk β))
      let F := T.tautological l
      let xl : Fin n → Module.End ℚ (MvPolynomial (Fin n) ℚ ⊗[ℚ] M.carrier) := fun i =>
        LinearMap.lTensor (MvPolynomial (Fin n) ℚ) (M.xl i)
      let xr : Fin n → Module.End ℚ (MvPolynomial (Fin n) ℚ ⊗[ℚ] M.carrier) := fun i =>
        LinearMap.lTensor (MvPolynomial (Fin n) ℚ) (M.xr i)
      let y : Fin n → Module.End ℚ (MvPolynomial (Fin n) ℚ ⊗[ℚ] M.carrier) := fun i =>
        LinearMap.rTensor M.carrier
          (LinearMap.mulLeft ℚ (MvPolynomial.X i : MvPolynomial (Fin n) ℚ))
      let h : Fin n → Module.End ℚ (MvPolynomial (Fin n) ℚ ⊗[ℚ] M.carrier) := fun i =>
        LinearMap.lTensor (MvPolynomial (Fin n) ℚ)
          (hTwo l (M.xl i : Module.End ℚ M.carrier) (M.xr (w⁻¹ i)))
      F ∘ₗ T.yification.D = T.yification.D ∘ₗ F ∧
      F = (∑ i : Fin n, LinearMap.rTensor M.carrier (MvPolynomial.pderiv i).toLinearMap ∘ₗ h i) +
        LinearMap.lTensor (MvPolynomial (Fin n) ℚ) (T.u l) ∧
      (∀ i, F ∘ₗ xl i = xl i ∘ₗ F ∧ F ∘ₗ xr i = xr i ∘ₗ F ∧ F ∘ₗ y i - y i ∘ₗ F = h i) ∧
      (∀ m : ℕ, 1 ≤ m → F ∘ₗ T.tautological m = T.tautological m ∘ₗ F) ∧
      ∀ a b : ℤ, ∀ t ∈ extensionPiece (ι := Fin n) M.piece a b,
        F t ∈ extensionPiece M.piece (a + 2 * l) (b - 2)) ∧
    ∀ (n : ℕ) (β : List (Fin (n - 1) × Bool))
      (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1),
      Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk β)) L →
      ∀ r : Fin n, ∃ hσ : ∀ i, (Braid.BraidGroup.toPerm n
        (Braid.BraidGroup.mk n (FreeGroup.mk β)))⁻¹.SameCycle r i,
      let T := rouquierAction ℚ n β
      let M := rouquierEH ℚ n β
      let x := T.xAct r
      let y := T.yAct (Quotient.mk _ r)
      let F := T.tautologicalHomology (fun _ => r) fun c => Quotient.inductionOn c fun i =>
          Quotient.sound (hσ i)
      let I := LinearMap.range x
      let J := LinearMap.range x ⊔ LinearMap.range y
      (∀ i, T.xAct i = x ∧ T.yAct (Quotient.mk _ i) = y) ∧
      (∀ l : ℕ, 1 ≤ l →
        F l ∘ₗ x = x ∘ₗ F l ∧ F l ∘ₗ y - y ∘ₗ F l = (l : ℚ) • x ^ (l - 1) ∧
        (∀ m : ℕ, 1 ≤ m → F l ∘ₗ F m = F m ∘ₗ F l) ∧
        (∀ z ∈ I, F l z ∈ I) ∧
        ∀ a j b : ℤ, ∀ z ∈ T.homologyPiece a j b, F l z ∈ T.homologyPiece (a + 2 * l) j (b - 2)) ∧
      (∀ l : ℕ, 2 ≤ l → (∀ z, F l (y z) - y (F l z) ∈ I) ∧ ∀ z ∈ J, F l z ∈ J) ∧
      (∃ z ∈ J, F 1 z ∉ J) ∧
      (∃ e : (T.YifiedHomology ⧸ J) ≃ₗ[ℚ] M.BasepointHomology Finset.univ r,
        (∀ a j b : ℤ, ((T.homologyPiece a j b).map J.mkQ).map e.toLinearMap =
          M.basepointPiece Finset.univ r a j b) ∧
        ∀ (l : ℕ) (hl : 2 ≤ l) (z : T.YifiedHomology), e (J.mkQ (F l z)) =
          T.basepointClass r (Finset.erase_subset _ _) hσ l hl (e (J.mkQ z))) ∧
      (∀ (l : ℕ) (hl : 2 ≤ l),
        let G := T.basepointClass r (Finset.erase_subset _ _) hσ l hl
        (∀ (m : ℕ) (hm : 2 ≤ m),
          G ∘ₗ T.basepointClass r (Finset.erase_subset _ _) hσ m hm =
            T.basepointClass r (Finset.erase_subset _ _) hσ m hm ∘ₗ G) ∧
        ∀ a j b : ℤ, ∀ z ∈ M.basepointPiece Finset.univ r a j b,
          G z ∈ M.basepointPiece Finset.univ r (a + 2 * l) j (b - 2)) ∧
      ∀ (n' : ℕ) (β' : List (Fin (n' - 1) × Bool)),
        Braid.IsClosure (Braid.BraidGroup.mk n' (FreeGroup.mk β')) L →
        ∀ r' : Fin n', ∃ hσ' : ∀ i, (Braid.BraidGroup.toPerm n'
          (Braid.BraidGroup.mk n' (FreeGroup.mk β')))⁻¹.SameCycle r' i,
        let T' := rouquierAction ℚ n' β'
        (∃ (Δa Δj Δb : ℤ) (e : T.YifiedHomology ≃ₗ[ℚ] T'.YifiedHomology),
          (∀ z, e (x z) = T'.xAct r' (e z) ∧ e (y z) = T'.yAct (Quotient.mk _ r') (e z) ∧
            ∀ l : ℕ, 1 ≤ l → e (F l z) =
                T'.tautologicalHomology (fun _ => r')
                    (fun c => Quotient.inductionOn c fun i => Quotient.sound (hσ' i)) l (e z)) ∧
          ∀ a j b : ℤ, (T.homologyPiece a j b).map e.toLinearMap =
            T'.homologyPiece (a + Δa) (j + Δj) (b + Δb)) ∧
        ∃ (Δa Δj Δb : ℤ) (e : M.BasepointHomology Finset.univ r ≃ₗ[ℚ]
            (rouquierEH ℚ n' β').BasepointHomology Finset.univ r'),
          (∀ (l : ℕ) (hl : 2 ≤ l) z, e (T.basepointClass r (Finset.erase_subset _ _) hσ l hl z) =
            T'.basepointClass r' (Finset.erase_subset _ _) hσ' l hl (e z)) ∧
          ∀ a j b : ℤ, (M.basepointPiece Finset.univ r a j b).map e.toLinearMap =
            (rouquierEH ℚ n' β').basepointPiece Finset.univ r' (a + Δa) (j + Δj) (b + Δb) := by
  refine ⟨fun n β l hl => ?_, fun n β L hL r => ⟨fun i => (hL.sameCycle_toPerm r i).inv, ?_⟩⟩
  · intro T M w F xl xr y h
    exact ⟨(T.commute_tautological_D l).eq, T.tautological_eq_sum l,
      fun i => ⟨(T.commute_xl_tautological l i).eq.symm, (T.commute_xr_tautological l i).eq.symm,
        T.tautological_mul_coeffMulX_sub l i⟩,
      fun m _ => (T.commute_tautological l m).eq,
      fun a b t ht => T.tautological_mem_extensionPiece l ht⟩
  intro T M x y F I J
  have hσ : ∀ i, (Braid.BraidGroup.toPerm n
      (Braid.BraidGroup.mk n (FreeGroup.mk β)))⁻¹.SameCycle r i :=
    fun i => (hL.sameCycle_toPerm r i).inv
  refine ⟨fun i => ⟨T.xAct_eq_of_sameCycle (hσ i), T.yAct_eq_of_sameCycle (hσ i)⟩,
    fun l _ => ⟨T.tautologicalHomology_comp_xAct hσ l, ?_,
      fun m _ => T.tautologicalHomology_comm hσ l m,
      fun z hz => T.tautologicalHomology_mem_range_xAct hσ l hz,
      fun a j b z hz => T.tautologicalHomology_mem_homologyPiece hσ l hz⟩,
    fun l hl => ⟨fun z => T.tautologicalHomology_yAct_sub_mem hσ hl z,
      fun z hz => T.tautologicalHomology_mem_sup hσ hl hz⟩,
    rouquierAction_exists_tautologicalHomology_one_notMem n β r hσ, ?T5,
    fun l hl => ⟨fun m hm => T.basepointClass_comm _ hσ hl hm,
      fun a j b z hz => T.basepointClass_mem_basepointPiece _ hσ hl hz⟩,
    fun n' β' hL' r' => ⟨fun i => (hL'.sameCycle_toPerm r' i).inv, ?_⟩⟩
  · exact sub_eq_iff_eq_add.mpr (T.tautologicalHomology_commutator_yAct hσ l)
  case T5 =>
    exact (exists_quotientEquiv_basepointHomology_rouquier n β r hσ).imp fun _ h =>
      ⟨h.1, h.2.1⟩
  intro T'
  have hσ' : ∀ i, (Braid.BraidGroup.toPerm n'
      (Braid.BraidGroup.mk n' (FreeGroup.mk β')))⁻¹.SameCycle r' i :=
    fun i => (hL'.sameCycle_toPerm r' i).inv
  have hrel := tautologicalRel_of_isClosure ℚ hL hL'
  obtain ⟨Δa, Δj, Δb, e, -, hp, hx, hy, -, hF⟩ := hrel.2 r hσ r' hσ'
  obtain ⟨Δa', Δj', Δb', e', he', hp', -⟩ :=
    exists_reducedEquiv_of_tautologicalRel ℚ _ _ hrel r hσ r' hσ'
  refine ⟨⟨Δa, Δj, Δb, e, fun z => ⟨LinearMap.congr_fun hx z, LinearMap.congr_fun hy z,
    fun l _ => LinearMap.congr_fun (hF l) z⟩, hp⟩, Δa', Δj', Δb', ?_⟩
  obtain ⟨p, hpp, hpF, -⟩ := T.exists_basepointHomologyEquiv_prod hσ
  obtain ⟨p', hpp', hpF', -⟩ := T'.exists_basepointHomologyEquiv_prod hσ'
  refine ⟨p.trans ((e'.prodCongr e').trans p'.symm), fun l hl z => ?_, fun a j b => ?_⟩
  · apply p'.injective
    erw [hpF' l hl]
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
      LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      LinearEquiv.prodCongr_apply, LinearEquiv.prodCongr_apply, hpF l hl z]
    exact Prod.ext (he' l hl _) (he' l hl _)
  · refine Submodule.map_injective_of_injective p'.injective ?_
    rw [hpp', ← Submodule.map_comp]
    ext ⟨u, v⟩
    simp only [Submodule.mem_map, Submodule.mem_prod]
    constructor
    · rintro ⟨z, hz, hzuv⟩
      have hz' := (hpp a j b).le (Submodule.mem_map_of_mem hz)
      simp at hzuv hz'
      obtain ⟨rfl, rfl⟩ := hzuv
      refine ⟨(hp' a j b).le (Submodule.mem_map_of_mem hz'.1), ?_⟩
      rw [show a + Δa' + 2 = a + 2 + Δa' by ring, show j + Δj' - 1 = j - 1 + Δj' by ring]
      exact (hp' (a + 2) (j - 1) b).le (Submodule.mem_map_of_mem hz'.2)
    · rintro ⟨hu, hv⟩
      obtain ⟨u₀, hu₀, rfl⟩ := (hp' a j b).ge hu
      rw [show a + Δa' + 2 = a + 2 + Δa' by ring, show j + Δj' - 1 = j - 1 + Δj' by ring] at hv
      obtain ⟨v₀, hv₀, rfl⟩ := (hp' (a + 2) (j - 1) b).ge hv
      obtain ⟨z, hz, hze⟩ := (hpp a j b).ge (show (u₀, v₀) ∈ _ from ⟨hu₀, hv₀⟩)
      exact ⟨z, hz, by simp_all⟩

end Soergel
