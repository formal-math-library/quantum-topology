import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.CotangentBundle
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.Smooth
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Chain
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.CotangentUnit
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SpecialLinearTwist
import Canon.Lemmas.Hamiltonian.Powers
import Canon.Lemmas.Hamiltonian.Square
import Canon.Lemmas.Poisson.PlaneBracket
import Canon.Lemmas.StatementNotions.CotangentNormalForm
import Canon.Lemmas.StatementNotions.TorusPower
import Canon.StatementNotions.CotangentExchange

/-!
# Tests for symmetries and the twisted cotangent bundle

* A Hamiltonian algebra is symmetric if it has a symmetry.  On a point with levels the trivial
  action is one exactly if the levels agree, and on lines with their coordinates as moment maps the
  only one permutes the coordinates.  Exchanging the coordinates of the symplectic plane is none.
* For every involution `θ` of a group `G` there is one Hamiltonian algebra with a symmetry, up to
  isomorphism, that is `T*G` with one copy of `G` acting through `θ`.
* For `SL_n` and the inverse transpose the exchange transposes the matrices.  For the torus and the
  inversion it is the identity, and the translation by `-1` is another symmetry.
-/

noncomputable section

open TensorProduct HopfAlgebra ComplexAlgebraicGroup HamiltonianAlgebra HamiltonianWitness
open FurtherTheory.GinzburgKazhdan (cotangentEval_baseFunction cotangentEval_fibreFunction)
open GarsideBaxter.MooreTachikawa (GroupInvolution)

namespace StatementNotions.CotangentExchangeSanity

variable {G : ComplexAlgebraicGroup} {α : Type}

section Symmetry

/-- An algebra is symmetric if the permutations of the copies of the group act on it. -/
theorem isSymmetric_iff (X : HamiltonianAlgebra fun _ : α ↦ G) :
    X.IsSymmetric ↔ ∃ σ, IsSymmetry X σ :=
  Iff.rfl

/-- The permutations may act trivially on a point with levels exactly if the levels agree. -/
theorem isSymmetry_levels_iff (c : α → ℂ) : IsSymmetry (levels c) 1 ↔ ∀ a b, c a = c b := by
  classical
  constructor
  · intro h a b
    have h1 := h.2.2 (Equiv.swap a b) a (tangent 1)
    rw [Equiv.swap_apply_left] at h1
    exact (comoment_levels_tangent c a).symm.trans (h1.trans (comoment_levels_tangent c b))
  · intro h
    refine ⟨fun _ _ _ ↦ rfl, fun p i g a ↦ ?_, fun p i ξ ↦ ?_⟩
    · exact (act_levelAction (c i) g a).trans (act_levelAction (c (p i)) g a).symm
    · exact (comoment_levels c i ξ).trans ((congrArg (· * _) (h i (p i))).trans
        (comoment_levels c (p i) ξ).symm)

/-- On lines with their coordinates as moment maps the permutations act by permuting the
coordinates, and in no other way. -/
theorem isSymmetry_coordinates_iff
    (σ : Equiv.Perm α →* (MvPolynomial α ℂ ≃ₐ[ℂ] MvPolynomial α ℂ)) :
    IsSymmetry (central fun i : α ↦ (MvPolynomial.X i : MvPolynomial α ℂ)) σ ↔
      ∀ p i, σ p (MvPolynomial.X i) = MvPolynomial.X (p i) := by
  have hX : ∀ i, (centralAction (MvPolynomial.X i : MvPolynomial α ℂ)).comoment (tangent 1) =
      MvPolynomial.X i := fun i ↦ comoment_centralAction_tangent _
  constructor
  · intro h p i
    exact (congrArg (σ p) (hX i).symm).trans ((h.2.2 p i (tangent 1)).trans (hX (p i)))
  · intro h
    refine ⟨fun _ _ _ ↦ (congrArg _ (PoissonPlane.zeroBracket_apply _ _)).trans
        ((map_zero _).trans (PoissonPlane.zeroBracket_apply _ _).symm),
      fun _ _ g x ↦ (congrArg _ (act_centralAction _ g x)).trans (act_centralAction _ g _).symm,
      fun p i ξ ↦ (map_smul (σ p) _ _).trans (congrArg (levelComoment 1 ξ • ·) (h p i))⟩

/-- Exchanging the coordinates of the symplectic plane changes the sign of the bracket. -/
theorem not_isSymmetry_plane :
    ¬ IsSymmetry (inert multiplicativeGroup (Fin 2) (PoissonPlane.planeBracket (k := ℂ) 1))
      (PoissonPlane.swapAction ℂ) := by
  intro h
  have h1 : PoissonPlane.swapAction ℂ (Equiv.swap 0 1)
      ((PoissonPlane.planeBracket 1).bracket (MvPolynomial.X 0) (MvPolynomial.X 1)) =
      (PoissonPlane.planeBracket 1).bracket
        (PoissonPlane.swapAction ℂ (Equiv.swap 0 1) (MvPolynomial.X 0))
        (PoissonPlane.swapAction ℂ (Equiv.swap 0 1) (MvPolynomial.X 1)) := h.1 _ _ _
  rw [PoissonPlane.planeBracket_X_X, map_one, PoissonPlane.swapAction_apply,
    PoissonPlane.swapAction_apply, MvPolynomial.rename_X, MvPolynomial.rename_X,
    Equiv.swap_apply_left, Equiv.swap_apply_right, (PoissonPlane.planeBracket 1).bracket_swap,
    PoissonPlane.planeBracket_X_X] at h1
  exact one_ne_zero (self_eq_neg.1 h1)

end Symmetry

section Cotangent

variable {θ : G.functions →ₐc[ℂ] G.functions}

/-- Two copies of the group, the first one acting on the left. -/
def leftRight : Unit ⊕ Unit ≃ Fin 2 :=
  (finTwoEquiv.trans Equiv.boolEquivPUnitSumPUnit).symm

/-- For every involution of a group its cotangent bundle exists, with one copy of the group acting
through the involution and with a symmetry. -/
theorem exists_isCotangentThrough (hθ : Function.Involutive θ) :
    ∃ (X : HamiltonianAlgebra fun _ : Fin 2 ↦ G)
      (σ : Equiv.Perm (Fin 2) →* (X.carrier ≃ₐ[ℂ] X.carrier)),
      IsSymmetry X σ ∧ IsCotangentThrough θ X σ := by
  have := smooth_of_charZero (k := ℂ) (H := G.functions)
  obtain ⟨T, ⟨e, he⟩, -⟩ := exists_isCotangent_of_smooth G
  let Y : HamiltonianAlgebra fun _ : Fin 2 ↦ G := (unsplit T).reindex leftRight.symm
  have hY : Y.IsCotangentAlong leftRight := ⟨e, he.bracket_base, he.bracket_fibre_base,
    he.bracket_fibre, he.act_left_base, he.act_left_fibre, he.act_right_base, he.act_right_fibre,
    he.comoment_left, he.comoment_right⟩
  exact ⟨_, exists_isSymmetry hθ (i := 1) (u := leftRight)
    (GarsideBaxter.MooreTachikawa.isCotangent_split_of_isomorphic
      (GarsideBaxter.MooreTachikawa.isomorphic_reindex (isomorphic_actThrough_of_involutive hθ)
        leftRight) hY)⟩

variable {X : HamiltonianAlgebra fun _ : Fin 2 ↦ G}
  {σ : Equiv.Perm (Fin 2) →* (X.carrier ≃ₐ[ℂ] X.carrier)}

/-- Up to an isomorphism that respects the symmetries there is no other. -/
theorem exists_algEquiv_of_isCotangentThrough {Y : HamiltonianAlgebra fun _ : Fin 2 ↦ G}
    {τ : Equiv.Perm (Fin 2) →* (Y.carrier ≃ₐ[ℂ] Y.carrier)} (hσ : IsSymmetry X σ)
    (hX : IsCotangentThrough θ X σ) (hτ : IsSymmetry Y τ) (hY : IsCotangentThrough θ Y τ) :
    ∃ f : X.carrier ≃ₐ[ℂ] Y.carrier,
      (∀ a b, f (X.poisson.bracket a b) = Y.poisson.bracket (f a) (f b)) ∧
      (∀ i (g : G.Point) a, f ((X.action i).act g a) = (Y.action i).act g (f a)) ∧
      (∀ i (ξ : G.LieAlg), f ((X.action i).comoment ξ) = (Y.action i).comoment ξ) ∧
      ∀ p a, f (σ p a) = τ p (f a) :=
  have := smooth_of_charZero (k := ℂ) (H := G.functions)
  hX.exists_algEquiv hσ hτ hY

open GarsideBaxter.MooreTachikawa Matrix in
/-- For `SL_n` and the inverse transpose the exchange of the two copies transposes the matrix of
coordinates of the group, on which the first copy acts by left multiplication. -/
theorem exists_matrix_transpose (n : ℕ) {X : HamiltonianAlgebra fun _ : Fin 2 ↦ specialLinear n}
    {σ : Equiv.Perm (Fin 2) →* (X.carrier ≃ₐ[ℂ] X.carrier)} (hσ : IsSymmetry X σ)
    (h : IsCotangentThrough (GroupInvolution.inverseTranspose n).hom X σ) :
    ∃ m : Matrix (Fin n) (Fin n) X.carrier, m.det = 1 ∧
      (∀ (g : (specialLinear n).Point) i j, (X.action 0).act g (m i j) =
        ∑ k, (pointMatrix g).1.adjugate i k • m k j) ∧
      ∀ i j, σ (Equiv.swap 0 1) (m i j) = m j i := by
  have := smooth_of_charZero (k := ℂ) (H := (specialLinear n).functions)
  obtain ⟨e, he, hes⟩ := h.exists_trivialization hσ 1 leftRight
  let b : (specialLinear n).functions →ₐ[ℂ] X.carrier :=
    e.toAlgHom.comp Algebra.TensorProduct.includeLeft
  refine ⟨Matrix.of fun i j ↦ b (entryFunction n i j), ?_, fun g i j ↦ ?_, fun i j ↦ ?_⟩
  · refine Eq.trans (AlgHom.map_det b (SpecialLinearFunctions.generic ℂ n)).symm ?_
    exact (congrArg b (SpecialLinearFunctions.det_generic ℂ n)).trans (map_one b)
  · refine (he.act_left_base g (entryFunction n i j)).trans ?_
    show b (leftShift (pointInv g) (entryFunction n i j)) = _
    rw [leftShift_entryFunction, map_sum, pointMatrix_pointInv]
    exact Finset.sum_congr rfl fun k _ ↦ map_smul b _ _
  · refine e.symm.injective (FurtherTheory.GinzburgKazhdan.ext_cotangentEval fun g ν ↦ ?_)
    refine (hes g ν (baseFunction (entryFunction n i j))).trans ?_
    refine Eq.trans ?_ (congrArg (cotangentEval g ν) (e.symm_apply_apply _)).symm
    have h1 : (pointMatrix (pointInv ((GroupInvolution.inverseTranspose n).point g) :
        (specialLinear n).Point)).1 = (pointMatrix g).1ᵀ := by
      have h2 := congrArg Subtype.val (inv_inv (pointMatrix g))
      rw [pointMatrix_pointInv, pointMatrix_inverseTranspose, ← Matrix.adjugate_transpose]
      exact congrArg Matrix.transpose h2
    exact (cotangentEval_baseFunction _ _ _).trans ((congrFun (congrFun h1 i) j).trans
      (cotangentEval_baseFunction g ν (entryFunction n j i)).symm)

/-- The antipode of the torus inverts the characters. -/
theorem antipode_character (n : ℤ) :
    antipodeAlgHom ℂ multiplicativeGroup.functions (character n) = character (-n) :=
  (AddMonoidAlgebra.antipode_single n 1).trans (by simp [character])

/-- For the torus and the inversion the exchange is the identity, as inverting twice does
nothing. -/
theorem swap_eq_one_of_isCotangentThrough
    {X : HamiltonianAlgebra fun _ : Fin 2 ↦ multiplicativeGroup}
    {σ : Equiv.Perm (Fin 2) →* (X.carrier ≃ₐ[ℂ] X.carrier)}
    (h : IsCotangentThrough (powerMap (-1)) X σ) : σ (Equiv.swap 0 1) = 1 := by
  have := smooth_of_charZero (k := ℂ) (H := multiplicativeGroup.functions)
  obtain ⟨-, i, u, e, -, he⟩ := h
  refine AlgEquiv.ext fun x ↦ e.symm.injective
    (FurtherTheory.GinzburgKazhdan.ext_cotangentEval fun g ν ↦ ?_)
  obtain ⟨y, rfl⟩ := e.surjective x
  rw [he, AlgEquiv.one_apply, e.symm_apply_apply]
  have h1 : pointInv (g.comp (powerMap (-1) :
      multiplicativeGroup.functions →ₐ[ℂ] multiplicativeGroup.functions)) = g :=
    algHom_ext fun n ↦ by
      show g (powerMap (-1) (antipodeAlgHom ℂ multiplicativeGroup.functions (character n))) = _
      rw [antipode_character, powerMap_character]
      simp
  have h2 : -(ν ∘ₗ PointDerivation.adjoint (pointInv g) ∘ₗ
      (PointDerivation.map (powerMap (-1))).toLinearMap) = ν := LinearMap.ext fun ξ ↦ by
    show -ν (PointDerivation.adjoint (pointInv g) (PointDerivation.map (powerMap (-1)) ξ)) = ν ξ
    rw [adjoint_eq, map_powerMap, map_smul]
    simp
  rw [h1, h2]

/-- The translation by `-1` is then a symmetry of `T*𝔾_m` as well, but not the one induced by the
inversion. -/
theorem exists_isSymmetry_not_isCotangentThrough :
    ∃ (X : HamiltonianAlgebra fun _ : Fin 2 ↦ multiplicativeGroup)
      (σ τ : Equiv.Perm (Fin 2) →* (X.carrier ≃ₐ[ℂ] X.carrier)),
      IsSymmetry X σ ∧ IsCotangentThrough (powerMap (-1)) X σ ∧
        IsSymmetry X τ ∧ ¬ IsCotangentThrough (powerMap (-1)) X τ := by
  have := smooth_of_charZero (k := ℂ) (H := multiplicativeGroup.functions)
  obtain ⟨X, σ, hσ, hX⟩ := exists_isCotangentThrough involutive_powerMap_neg_one
  have h1 := swap_eq_one_of_isCotangentThrough hX
  obtain ⟨e, he, -⟩ := hX.exists_trivialization hσ 1 leftRight
  let z : multiplicativeGroup.Point := point (-1)
  have hzinv : pointInv z = z := algHom_ext fun n ↦ by
    show z (antipodeAlgHom ℂ multiplicativeGroup.functions (character n)) = _
    rw [antipode_character, point_character, point_character, zpow_neg, ← inv_zpow, inv_neg,
      inv_one]
  have hz : ∀ x, (X.action 0).act z ((X.action 0).act z x) = x := fun x ↦ by
    have := (X.action 0).act_act_pointInv z x
    rwa [hzinv] at this
  let κ : X.carrier ≃ₐ[ℂ] X.carrier := AlgEquiv.ofAlgHom ((X.action 0).act z) ((X.action 0).act z)
    (AlgHom.ext hz) (AlgHom.ext hz)
  have hact : ∀ i (g : multiplicativeGroup.Point) a, (X.action i).act g a =
      (X.action (Equiv.swap 0 1 i)).act g a := fun i g a ↦ by
    have := hσ.2.1 (Equiv.swap 0 1) i g a
    rwa [h1] at this
  have hcom : ∀ i (ξ : multiplicativeGroup.LieAlg), (X.action i).comoment ξ =
      (X.action (Equiv.swap 0 1 i)).comoment ξ := fun i ξ ↦ by
    have := hσ.2.2 (Equiv.swap 0 1) i ξ
    rwa [h1] at this
  obtain ⟨τ, hτ, hτs⟩ := exists_isSymmetry_of_involutive (X := X) (κ := κ) hz
    (fun a b ↦ by
      show (X.action 0).act z _ = X.poisson.bracket ((X.action 0).act z a) ((X.action 0).act z b)
      simp only [HamiltonianAction.act_apply]
      exact (X.action 0).act_bracket z a b)
    (fun i g a ↦ by
      have h2 := X.act_comm 0 1 zero_ne_one z g a
      obtain rfl | rfl : i = 0 ∨ i = 1 := by decide +revert
      · exact (congrArg κ (hact 0 g a)).trans h2
      · exact h2.trans (hact 1 g _))
    (fun i ξ ↦ by
      have h2 := X.act_comoment 0 1 zero_ne_one z ξ
      obtain rfl | rfl : i = 0 ∨ i = 1 := by decide +revert
      · exact (congrArg κ (hcom 0 ξ)).trans h2
      · exact h2.trans (hcom 1 ξ))
  refine ⟨X, σ, τ, hσ, hX, hτ, fun h ↦ ?_⟩
  have h2 := DFunLike.congr_fun (hτs.symm.trans (swap_eq_one_of_isCotangentThrough h))
    (e (baseFunction (character 1)))
  have h3 := congrArg (cotangentEval (point 1) 0)
    (e.injective ((he.act_left_base z (character 1)).symm.trans h2))
  rw [cotangentEval_baseFunction, cotangentEval_baseFunction, hzinv] at h3
  have h4 : leftShift z (character 1) = (-1 : ℂ) • character 1 := by
    simp [leftShift, comul_character, z, point_character]
  rw [h4, map_smul, point_character] at h3
  norm_num at h3

end Cotangent

end StatementNotions.CotangentExchangeSanity

end
