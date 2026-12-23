/-
The value of the twist on the pieces of the stepped circle.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Generators.CylinderDiffeo
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.CutPiece
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.StateSumSystem
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.TwistUnion
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.TwistValue

/-!
# The twist on pieces

For all large `N` the value of a class of the Dehn twist on a piece of a product of the stepped
circle with the segment is the twist of the colour of its outgoing letter.  So the paragraph of
`θ` multiplies the vector of the identity symbol by the twist of its colour.

## Main results

* `ShortProofs.TuraevViroExtended.Pieces.isSteppedAlong_annulus`: the circles of the bent
  cylinder.
* `exists_value_eq_smul_of_isDehnTwist`: **the value of the twist on pieces**.
* `exists_act_theta_eq_smul`: **the paragraph of `θ` on the vector of the identity symbol**.
-/

open CategoryTheory hiding SimpleClass
open MonoidalCategory TensorCat StringNet
open Function Set BordismB DefectTQFT TuraevViro TuraevViro.Surfaces
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)
open scoped Manifold ContDiff

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

open TwoBordism (Class)

/-- **The circles of the bent cylinder are stepped along its loops.** -/
theorem isSteppedAlong_annulus {N : ℕ} [NeZero N] (hN : 3 ≤ N) :
    ((steppedCircle N hN).sum (steppedCircle N hN).reverse).IsSteppedAlong annulusLoops N :=
  MarkedCurve.IsSteppedAlong.append (n := 1) (m := 1) (isSteppedAlong_steppedCircle hN)
    (isSteppedAlong_steppedCircle hN).reverse (fun i t => by fin_cases i; rfl)
    fun i t => by fin_cases i; rfl

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})

open Classical in
/-- **The value of the twist on pieces.**  For all large `N` every class of the Dehn twist of a
product acts on a piece between stepped circles as the twist of the outgoing colour. -/
theorem exists_value_eq_smul_of_isDehnTwist {S : BordismB circle circle}
    {c : (Icc (0 : ℝ) 1 × circle.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 1), 𝓡∂ (1 + 1)⟯ S.carrier}
    (h : IsProduct S id c) (hD₀ : D.1 ≠ 0)
    (hθ : IsRibbon (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality)) :
    ∃ N₀, ∀ (N : ℕ) [NeZero N] (hN : 3 ≤ N), N₀ ≤ N →
      ∀ (P : Piece (steppedCircle N hN) (steppedCircle N hN) S) (Y X : PUnit → Center C) (s : k),
        s ≠ 0 →
        (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality).hom.app
          (Y ⟨⟩ : DrinfeldCenter C) = s • 𝟙 _ →
        ∀ a : Class S S, a.IsDehnTwist → ∀ x, P.value k r D P Y X a x = s • x := by
  have hdim := categoryDim_ne_zero k D.2 hD₀
  let e : PUnit.{1} ⊕ PUnit.{1} ≃ Fin 2 :=
    { toFun := Sum.elim (fun _ => 0) fun _ => 1
      invFun := ![Sum.inl ⟨⟩, Sum.inr ⟨⟩]
      left_inv := fun x => by rcases x with _ | _ <;> rfl
      right_inv := fun i => by fin_cases i <;> rfl }
  let q : PUnit.{1} ⊕ PUnit.{1} → (circle.sum circle.reverse).carrier :=
    Sum.elim (fun _ => Sum.inl (1 : Circle)) fun _ => Sum.inr (1 : Circle)
  have hq : ∀ x, q x = annulusLoops (e x) 0 := fun x => by
    have h0 : Circle.exp (2 * Real.pi * 0) = 1 := by rw [mul_zero, Circle.exp_zero]
    rcases x with _ | _
    exacts [(congrArg Sum.inl h0).symm, (congrArg Sum.inr h0).symm]
  obtain ⟨γ, hγ, hends, N₀, hN₀⟩ := exists_twistSurface h (fun _ => rfl) e hq
  refine ⟨N₀, fun N _ hN hle P Y X s hs hY a ha x => ?_⟩
  obtain ⟨hN2, U, hU, -, φ, v, hcut, p, hstr, hP, hord⟩ := hN₀ N hle
  have hap := isApart_twist hγ hends (by omega : 0 < N) hcut
  obtain ⟨U', τ, ρ₀, ρ₁, -, hfaces, hpt, hpos, hcut', -, hU', hρ₀, hρ₁, hlabφ, hlabv⟩ :=
    hcut.exists_orderedArcs hap (by omega) hU (i₀ := 0) (i₁ := 1) (by decide) rfl rfl
  have hstr' := hstr.of_equiv τ hfaces hpt
  have hP' : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → {a, b, c} ∈ U'.triangulation.faces →
      (U'.triangulation.IsPositiveOrdering S.bendIn.orientation ![a, b, c] ↔
        0 < area (p ∘ τ.symm) a b c) := fun a b c hab hac hbc hf => by
    obtain ⟨a, rfl⟩ := τ.surjective a
    obtain ⟨b, rfl⟩ := τ.surjective b
    obtain ⟨c, rfl⟩ := τ.surjective c
    rw [hpos, hP a b c (fun e => hab (congrArg τ e)) (fun e => hac (congrArg τ e))
      (fun e => hbc (congrArg τ e)) ((hfaces _).1 (by simpa using hf))]
    simp [area]
  have hord' : IsTwistOrdered (p ∘ τ.symm) hN2 (τ ∘ φ) fun i a => τ (v i a) := by
    simpa [IsTwistOrdered] using hord
  have hl : IsCircleLoops annulusLoops := isCircleLoops_annulusLoops
  have hst : ((steppedCircle N hN).sum (steppedCircle N hN).reverse).IsSteppedAlong
      annulusLoops N := isSteppedAlong_annulus hN
  obtain ⟨E₁, hE₁⟩ := TwoBordism.Class.exists_rep (Class.id S.bendIn)
  obtain ⟨K₁⟩ := (P.nonempty_triangulation_cutThrough hl (by omega) hst hcut' E₁ hU').1
  obtain ⟨V, rfl⟩ := TwoBordism.Class.exists_rep a
  obtain ⟨K⟩ := nonempty_cobordismTriangulation (ShortProofs.TuraevViro.bendTwo V)
    (SurfaceTriangulation.AgreeOnCircles.refl U') hU'.haveNoCommonChord
  refine (P.bijective_rangeValue_cutThrough k r D hU' hD₀ hE₁ K₁ (Sum.elim Y X)).injective ?_
  refine ((P.rangeValue_value k r D hD₀ P hE₁ K₁ hE₁ K₁ K Y X x).trans ?_).trans
    (map_smul _ s x).symm
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hval := IsTwistOrdered.rangeValue_eq_smul_id r D hD₀ h e hγ hends hU' hcut' hstr' hP'
    hord' hρ₀ hρ₁ hlabφ hlabv (Sum.elim Y X) (inv_ne_zero hs)
    (fun hg hlabel h₀ hs₀ h₁ hs₁ gr θ x hx => hord'.bandFunctional_eq_mul e hq hγ hends hcut'
      hstr' hP' hdim hθ ⟨r.1, r.2.1⟩ r.2.2.1 hρ₁.injective hlabφ hlabv (Sum.elim Y X) hs hY hg
      hlabel h₀ hs₀ h₁ hs₁ gr θ D.1⁻¹ hx) ha rfl K
  refine (LinearMap.congr_fun hval _).trans ?_
  rw [inv_inv]
  rfl

section Theta

variable {k : Type} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1}}
  (D : {D : k // TensorCat.IsGlobalDimension k C D}) {κ : CircleColours k C}
  {I : BordismPresentation.Model.BuildInput}

open BordismPresentation BordismPresentation.Model Bicategory in
/-- **The paragraph of `θ`.**  For all large `N`, in the system of any choice of pieces on the
stepped circle, coloured by simple objects of the centre, it multiplies the vector of the identity
symbol by the twist of the dual of its colour. -/
theorem exists_act_theta_eq_smul (hI : I.IsCircleInput) (hD₀ : D.1 ≠ 0) :
    ∃ N₀, ∀ (N : ℕ) [NeZero N] (hN : 3 ≤ N), N₀ ≤ N →
      ∀ (P : PieceChoice (steppedCircle N hN) (fun x => dataHom.{1, 1, 1, 0} I.data x) r κ)
        (σ₀ : κ.Colour → TensorCat.SimpleClass (DrinfeldCenter C)),
        (∀ i, κ.obj i = ((σ₀ i).out : DrinfeldCenter C)) → ∀ (i : κ.Colour) (t : k),
        (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality).hom.app
          (HasRightDual.rightDual (σ₀ i).out : DrinfeldCenter C) =
            t • 𝟙 (HasRightDual.rightDual (σ₀ i).out : DrinfeldCenter C) →
        ((P.system D hD₀ (G₂ := CylinderCell.{0}) fun c : CylinderCell _ _ =>
            dataHom₂ I.data c.1).act (Paragraph.ofGen (G₂ := CylinderCell.{0}) ⟨.theta, .theta⟩)
          i i (P.symVec (.id RibbonGen₁.A) i)) = t • P.symVec (.id RibbonGen₁.A) i := by
  have hdim := categoryDim_ne_zero k D.2 hD₀
  have hC : IsFusion k C := inferInstance
  have hfus : IsFusion k (DrinfeldCenter C) := DrinfeldCenter.isFusion_of_isFusion k hC hdim
  have hθ : IsRibbon (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) :=
    (DrinfeldCenter.isModular_pivotalTwist k hC hdim).1.2
  set θ := pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality
  obtain ⟨ι, ι', -, -, σ, δ, -, -, -, -, -, -, htw⟩ := hI.circleCells
  obtain ⟨c, hc⟩ := (BordismBicat.monoidalCells 1).hom_id I.data.obj
  obtain ⟨N₀, h⟩ := exists_value_eq_smul_of_isDehnTwist r D hc hD₀ hθ
  refine ⟨N₀, fun N _ hN hle P σ₀ hobj i t ht => ?_⟩
  have hX := IsLocallyFinite.bijective_algebraMap_end k (σ₀ i).out
  have hdual : 𝟙 (HasRightDual.rightDual (σ₀ i).out : DrinfeldCenter C) ≠ 0 :=
    Pivotal.id_ne_zero_dual (σ₀ i).out _ (id_ne_zero_of_bijective_algebraMap hX)
  have hts : t = twistScalar k θ (σ₀ i).out := by
    rw [← hθ.twistScalar_rightDual k hX, twistScalar, ht]
    exact (endScalar_smul_id k hdual t).symm
  refine h N hN hle _ _ _ t (hts ▸ twistScalar_ne_zero k θ hX) ?_ _ htw _
  show θ.hom.app (κ.obj i : DrinfeldCenter C) = t • 𝟙 (κ.obj i : DrinfeldCenter C)
  rw [hobj i, hts]
  exact (twistScalar_smul_id k θ hX).symm

end Theta

end ShortProofs.TuraevViroExtended.Pieces

end
