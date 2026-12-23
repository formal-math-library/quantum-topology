import Canon.Algebra.Lie.TraceForm
import Canon.AlgebraicGeometry.Group.Reductive.ChevalleyInvolution
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Gluing
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.SplitStructure.Basic
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.ExistsPinning
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Twist
import Canon.Lemmas.Hamiltonian.Powers
import Canon.Lemmas.StatementNotions.ActThrough
import Canon.Lemmas.StatementNotions.SpecialLinearCartan
import Canon.Lemmas.StatementNotions.SpecialLinearCubic
import Canon.Lemmas.StatementNotions.TorusPower
import Canon.StatementNotions.ChevalleyTwist

/-!
# Tests for Chevalley involutions and twisted factors

* For a connected reductive group a Chevalley involution is an involution that inverts every element
  of some maximal torus.  These are the Chevalley involutions of the splittings of the group, and on
  the Lie algebra each gives one of a Cartan subalgebra.
* The inverse transpose of `SL_n` is a Chevalley involution.  For `SL₂` it is inner, and no inner
  automorphism of `SL₃` is one.  The only one of the torus is the inversion, and the identity is one
  only if the Lie algebra is trivial.
* Through the `m`-th power map of one torus among several the level of its moment map is multiplied
  by `m`.  Through an inner automorphism nothing changes up to isomorphism, but `T*SL₃` is no longer
  `T*SL₃` when one copy of the group acts through the inverse transpose.
* An involution may be moved from one side of a gluing to the other.  So if one copy of `G` in `T*G`
  acts through it, gluing it to a factor that acts through the same involution changes nothing.
-/

noncomputable section

open HopfAlgebra ComplexAlgebraicGroup HamiltonianAlgebra HamiltonianWitness
open GarsideBaxter.MooreTachikawa (GroupInvolution isomorphic_trans isomorphic_symm)

namespace StatementNotions.ChevalleyTwistSanity

section ChevalleyInvolution

/-- The inverse transpose of `SL_n` is a Chevalley involution: it inverts the diagonal matrices. -/
theorem isChevalleyInvolution_inverseTranspose (n : ℕ) :
    IsChevalleyInvolution (GroupInvolution.inverseTranspose n).hom :=
  ⟨(GroupInvolution.inverseTranspose n).involutive, diagonalLie n, isCartanSubalgebra_diagonalLie n,
    fun _ hξ ↦ map_inverseTranspose n hξ⟩

/-- Some inner automorphism of `SL₂` is a Chevalley involution. -/
theorem exists_isChevalleyInvolution_inner : ∃ g : (specialLinear 2).Point,
    IsChevalleyInvolution (G := specialLinear 2) (pointConjugationHom g) := by
  obtain ⟨g, hg⟩ := exists_inverseTranspose_two_eq
  exact ⟨g, hg ▸ isChevalleyInvolution_inverseTranspose 2⟩

/-- No inner automorphism of `SL₃` is a Chevalley involution. -/
theorem not_isChevalleyInvolution_inner (g : (specialLinear 3).Point) :
    ¬ IsChevalleyInvolution (G := specialLinear 3) (pointConjugationHom g) := fun ⟨_, H, hH, h⟩ ↦
  not_forall_adjoint_eq_neg g H (hH := hH) fun ξ hξ ↦
    (map_pointConjugationEquiv g ξ).symm.trans (h ξ hξ)

/-- The only Chevalley involution of the torus `𝔾_m` is the inversion. -/
theorem isChevalleyInvolution_torus_iff
    (θ : multiplicativeGroup.functions →ₐc[ℂ] multiplicativeGroup.functions) :
    IsChevalleyInvolution θ ↔ θ = powerMap (-1) := by
  constructor
  · rintro ⟨-, H, hH, h⟩
    exact eq_powerMap_neg_one fun ξ ↦ h ξ ((isCartanSubalgebra_iff H).1 hH ▸ trivial)
  · rintro rfl
    exact ⟨involutive_powerMap_neg_one, ⊤, (isCartanSubalgebra_iff ⊤).2 rfl, fun ξ _ ↦
      (map_powerMap _ ξ).trans (by simp)⟩

/-- The identity is a Chevalley involution only if the Lie algebra is trivial. -/
theorem isChevalleyInvolution_id_iff (G : ComplexAlgebraicGroup) :
    IsChevalleyInvolution (BialgHom.id ℂ G.functions) ↔ Subsingleton G.LieAlg := by
  constructor
  · rintro ⟨-, H, hH, h⟩
    have := IsAddTorsionFree.of_isTorsionFree ℂ G.LieAlg
    by_contra hne
    have := not_subsingleton_iff_nontrivial.1 hne
    exact LieSubalgebra.ne_bot_of_isCartanSubalgebra H
      ((LieSubalgebra.eq_bot_iff _).2 fun ξ hξ ↦ self_eq_neg.1 (h ξ hξ))
  · intro h
    exact ⟨fun _ ↦ rfl, ⊤, inferInstance, fun ξ _ ↦ Subsingleton.elim _ _⟩

/-- If the Lie algebra is trivial, as for a finite group, the involutions are all Chevalley. -/
theorem isChevalleyInvolution_iff_involutive (G : ComplexAlgebraicGroup) [Subsingleton G.LieAlg]
    (θ : G.functions →ₐc[ℂ] G.functions) : IsChevalleyInvolution θ ↔ Function.Involutive θ :=
  ⟨fun h ↦ h.involutive, fun h ↦ ⟨h, ⊤, inferInstance, fun _ _ ↦ Subsingleton.elim _ _⟩⟩

/-- For a connected reductive group the notion is that of the source: an involution that sends every
element of some maximal torus to its inverse. -/
theorem isChevalleyInvolution_iff_exists_maximalTorus (G : ComplexAlgebraicGroup)
    [ConnectedSpace (PrimeSpectrum G.functions)] (hG : IsReductive ℂ G.functions)
    (θ : G.functions →ₐc[ℂ] G.functions) :
    IsChevalleyInvolution θ ↔ Function.Involutive θ ∧
      ∃ (X : Type) (_ : AddCommGroup X) (_ : Module.Free ℤ X) (_ : Module.Finite ℤ X)
        (φ : G.functions →ₐc[ℂ] AddMonoidAlgebra ℂ X), Function.Surjective φ ∧
        Minimal (IsOppositeBorelPair.IsTorus ℂ)
          (RingHom.ker (φ : G.functions →ₐ[ℂ] AddMonoidAlgebra ℂ X)) ∧
        ∀ t : AddMonoidAlgebra ℂ X →ₐ[ℂ] ℂ,
          (t.comp (φ : G.functions →ₐ[ℂ] AddMonoidAlgebra ℂ X)).comp
              (θ : G.functions →ₐ[ℂ] G.functions) =
            pointInv (t.comp (φ : G.functions →ₐ[ℂ] AddMonoidAlgebra ℂ X)) := by
  constructor
  · rintro ⟨hθ, H, hH, h⟩
    obtain ⟨X, _, _, _, φ, hφ, hmax, rfl⟩ := exists_maximalTorus_range_map_eq hG H
    exact ⟨hθ, X, _, ‹_›, ‹_›, φ, hφ, hmax, forall_comp_eq_pointInv_iff.2 h⟩
  · rintro ⟨hθ, X, _, _, _, φ, hφ, hmax, h⟩
    exact ⟨hθ, (PointDerivation.map φ).range, isCartanSubalgebra_range_map hG hφ hmax,
      forall_comp_eq_pointInv_iff.1 h⟩

/-- For a connected reductive group the Chevalley involutions are those of its splittings. -/
theorem isChevalleyInvolution_iff_exists_splitting (G : ComplexAlgebraicGroup)
    [ConnectedSpace (PrimeSpectrum G.functions)] (hG : IsReductive ℂ G.functions)
    (θ : G.functions ≃ₐc[ℂ] G.functions) :
    IsChevalleyInvolution (θ : G.functions →ₐc[ℂ] G.functions) ↔
      ∃ (ι X : Type) (_ : Finite ι) (_ : AddCommGroup X) (_ : Module.Free ℤ X)
        (_ : Module.Finite ℤ X)
        (S : SplitReductiveGroup ℂ G.functions ι X (Module.Dual ℤ X)),
        Minimal (IsOppositeBorelPair.IsTorus ℂ)
          (RingHom.ker (S.torus : G.functions →ₐ[ℂ] AddMonoidAlgebra ℂ X)) ∧
        S.IsChevalleyInvolution θ := by
  rw [isChevalleyInvolution_iff_exists_maximalTorus G hG]
  constructor
  · rintro ⟨hθ, X, _, _, _, φ, hφ, hmax, h⟩
    obtain ⟨ι, _, R, -, _, ⟨F⟩⟩ := hG.exists_rootDecomposition hφ fun ξ hξ ↦
      hG.mem_range_torusLieHom_of_forall_lie_eq_zero hφ hmax hξ
    obtain ⟨b, -⟩ := RootPairing.exists_base_isPos_of_closed (P := R) (S := ∅) (by simp) (by simp)
    obtain ⟨S, -, rfl⟩ := F.exists_splitReductiveGroup b
    exact ⟨ι, X, ‹_›, _, ‹_›, ‹_›, S, hmax, hθ, AlgHom.ext fun f ↦
      DFunLike.congr_fun (forall_comp_eq_pointInv_iff_comp.1 h) f⟩
  · rintro ⟨ι, X, _, _, _, _, S, hmax, hS⟩
    exact ⟨hS.involutive, X, _, ‹_›, ‹_›, S.torus, S.torus_surjective, hmax,
      forall_comp_eq_pointInv_iff_comp.2 (BialgHom.ext fun f ↦ DFunLike.congr_fun hS.torus_comp f)⟩

/-- On the Lie algebra a Chevalley involution is one of the Lie algebra relative to a Cartan
subalgebra. -/
theorem exists_isChevalleyInvolution_lie (G : ComplexAlgebraicGroup)
    (θ : G.functions →ₐc[ℂ] G.functions) (hθ : IsChevalleyInvolution θ) :
    ∃ (H : LieSubalgebra ℂ G.LieAlg) (ι : G.LieAlg ≃ₗ⁅ℂ⁆ G.LieAlg), H.IsCartanSubalgebra ∧
      LieAlgebra.IsChevalleyInvolution H ι ∧ ∀ ξ, ι ξ = PointDerivation.map θ ξ := by
  obtain ⟨hθ, H, hH, h⟩ := hθ
  have hinv : ∀ ξ, PointDerivation.map θ (PointDerivation.map θ ξ) = ξ := fun ξ ↦
    PointDerivation.ext fun f ↦ congrArg (PointDerivation.toForm ℂ G.functions ξ) (hθ f)
  exact ⟨H, { PointDerivation.map θ with
    invFun := PointDerivation.map θ
    left_inv := hinv
    right_inv := hinv }, hH, ⟨hinv, h⟩, fun _ ↦ rfl⟩

end ChevalleyInvolution

section ActThrough

variable {G : ComplexAlgebraicGroup} {α β : Type} [DecidableEq α] [DecidableEq β]

/-- A power of the torus acts on a point with a level for each copy.  Through the `m`-th power map
the level of the chosen copy is multiplied by `m`, and the other levels stay. -/
theorem isomorphic_actThrough_levels (m : ℤ) (c : α → ℂ) (i : α) :
    (levels (Function.update c i (m * c i))).Isomorphic (actThrough (powerMap m) (levels c) i) := by
  let d := Function.update c i (m * c i)
  refine isomorphic_actThrough_iff.2 ⟨AlgEquiv.refl, fun _ _ ↦ rfl,
    fun a _ g x ↦ (act_levelAction (d a) g x).trans (act_levelAction _ g x).symm,
    fun g x ↦ (act_levelAction (d i) g x).trans (act_levelAction _ _ x).symm, fun a ha ξ ↦ ?_,
    fun ξ ↦ ?_⟩
  · rw [comoment_levels, comoment_levels, Function.update_of_ne ha]
    rfl
  · rw [comoment_levels, comoment_levels, Function.update_self, map_powerMap, map_smul]
    show _ = c i * ((m : ℂ) * PointDerivation.toForm ℂ _ ξ (character 1))
    rw [← mul_assoc, mul_comm (c i)]
    rfl

/-- Acting through an involution twice, or through an inner automorphism, changes an algebra only up
to isomorphism. -/
theorem isomorphic_actThrough (X : HamiltonianAlgebra fun _ : α ↦ G) (i : α) :
    (∀ θ : G.functions →ₐc[ℂ] G.functions, Function.Involutive θ →
      X.Isomorphic (actThrough θ (actThrough θ X i) i)) ∧
    ∀ g : G.Point, X.Isomorphic (actThrough (pointConjugationHom g) X i) :=
  ⟨fun _ ↦ isomorphic_actThrough_of_involutive, isomorphic_actThrough_inner⟩

open GarsideBaxter.MooreTachikawa in
/-- For an involution this is the twist of the chosen factor. -/
theorem isomorphic_twist (θ : GroupInvolution G) (X : HamiltonianAlgebra fun _ : α ↦ G) (i : α) :
    (twist θ X fun a ↦ a = i).Isomorphic (actThrough θ.hom X i) :=
  isomorphic_actThrough_iff.2 ⟨AlgEquiv.refl, fun _ _ ↦ rfl,
    fun a ha g x ↦ (DFunLike.congr_fun (twistIf_act ..) x).trans (by simp [ha]),
    fun g x ↦ (DFunLike.congr_fun (twistIf_act ..) x).trans (by simp; rfl),
    fun a ha ξ ↦ (twistIf_comoment ..).trans (by simp [ha]),
    fun ξ ↦ (twistIf_comoment ..).trans (by simp; rfl)⟩

/-- The inverse transpose of `SL₂` changes an algebra only up to isomorphism, being inner. -/
theorem isomorphic_actThrough_two (X : HamiltonianAlgebra fun _ : α ↦ specialLinear 2) (i : α) :
    X.Isomorphic (actThrough (GroupInvolution.inverseTranspose 2).hom X i) := by
  obtain ⟨g, hg⟩ := exists_inverseTranspose_two_eq
  exact hg ▸ isomorphic_actThrough_inner g

/-- If one copy of `SL₃` in `T*SL₃` acts through the inverse transpose, the result is not
`T*SL₃`. -/
theorem not_isCotangentAlong_actThrough {X : HamiltonianAlgebra fun _ : α ↦ specialLinear 3}
    {u : Unit ⊕ Unit ≃ α} (hX : X.IsCotangentAlong u) (i : α) (v : Unit ⊕ Unit ≃ α) :
    ¬ (actThrough (GroupInvolution.inverseTranspose 3).hom X i).IsCotangentAlong v := by
  intro h
  obtain ⟨b, hb⟩ : ∃ b, b ≠ i := by
    obtain ⟨c | c, rfl⟩ := u.surjective i
    · exact ⟨u (.inr ()), u.injective.ne (by simp)⟩
    · exact ⟨u (.inl ()), u.injective.ne (by simp)⟩
  have h1 := GarsideBaxter.MooreTachikawa.SlThree.cubicMoment_isCotangentAlong hX hb
  have h2 := GarsideBaxter.MooreTachikawa.SlThree.cubicMoment_isCotangentAlong h hb
  rw [actThrough_action_of_ne _ _ _ hb, actThrough_action_self] at h2
  have := IsAddTorsionFree.of_isTorsionFree ℂ X.carrier
  refine cubicMoment_ne_zero hX i (self_eq_neg.1 ?_)
  rw [← cubicMoment_comp_inverseTranspose]
  exact add_left_cancel (h1.trans h2.symm)

/-- An involution may be moved from one side of a gluing to the other. -/
theorem isGluingAlong_actThrough_iff {γ : Type} {θ : G.functions →ₐc[ℂ] G.functions}
    (hθ : Function.Involutive θ) (X : HamiltonianAlgebra fun _ : α ↦ G)
    (Y : HamiltonianAlgebra fun _ : β ↦ G) (Z : HamiltonianAlgebra fun _ : γ ↦ G) (i : α) (j : β)
    (e : {a // a ≠ i} ⊕ {b // b ≠ j} ≃ γ) :
    (actThrough θ X i).IsGluingAlong Y Z i j e ↔ X.IsGluingAlong (actThrough θ Y j) Z i j e :=
  StatementNotions.isGluingAlong_actThrough_iff hθ

/-- If one copy of `G` in `T*G` acts through an involution, gluing it to a factor that acts through
the same involution changes nothing. -/
theorem isGluingAlong_cotangent [Algebra.Smooth ℂ G.functions]
    {θ : G.functions →ₐc[ℂ] G.functions} (hθ : Function.Involutive θ)
    {T : HamiltonianAlgebra fun _ : Unit ⊕ Unit ↦ G} (hT : T.IsCotangentAlong (Equiv.refl _))
    (X : HamiltonianAlgebra fun _ : β ↦ G) (j : β) :
    (actThrough θ T (.inr ())).IsGluingAlong (actThrough θ X j) X (.inr ()) j (replaceFactor j) :=
  (StatementNotions.isGluingAlong_actThrough_iff hθ).2
    ((HamiltonianAlgebra.isGluingAlong_cotangent hT X j).of_isomorphic
      (GarsideBaxter.MooreTachikawa.isomorphic_refl T) (isomorphic_actThrough_of_involutive hθ))

end ActThrough

end StatementNotions.ChevalleyTwistSanity

end
