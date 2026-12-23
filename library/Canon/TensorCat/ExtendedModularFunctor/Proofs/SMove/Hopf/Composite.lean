/-
A closed composite of two handles as one gluing along the torus.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.CohandleSquare
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Square
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Model.Cylinder
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Recognition.Relabel
import Canon.DGGPR.Proofs.StateSpace.Cylinder.Retarget
import Canon.DGGPR.Proofs.ClosedInvariant.TradeGlued
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Hopf.Weight

/-!
# A composite of two handles along their upper surface

A cobordism, a handle, the cylinder of a morphism, a reversed handle and a cobordism compose to
one gluing along the upper surface: the cylinder only changes the identification there, by a
diffeomorphism representing the morphism.  Across surfaces without first cohomology the weight
of the gluing is that of the morphism.

## Main results

* `BordismPresentation.ModularFunctor.exists_gluing_of_handles`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory DGGPR
open DGGPR.Spanning RibbonGraphB Set

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

/-- Five morphisms composed in two halves at a middle one. -/
theorem compose₅ {D : Type*} [Category D] {O O₁ O₂ O₃ O₄ O₅ : D} {a : O ⟶ O₁} {w : O₁ ⟶ O₂}
    {z : O₂ ⟶ O₃} {w' : O₃ ⟶ O₄} {b : O₄ ⟶ O₅} {n₁ : O ⟶ O₂} {n : O ⟶ O₃} {n₂ : O₃ ⟶ O₅}
    {k : O ⟶ O₅} (h₁ : a ≫ w = n₁) (h₂ : n₁ ≫ z = n) (h₃ : w' ≫ b = n₂) (h₄ : n ≫ n₂ = k) :
    a ≫ w ≫ z ≫ w' ≫ b = k := by
  subst h₁ h₂ h₃ h₄
  simp only [Category.assoc]

/-- Five morphisms composed from the middle outwards. -/
theorem compose₅' {D : Type*} [Category D] {O O₁ O₂ O₃ O₄ O₅ : D} {a : O ⟶ O₁} {w : O₁ ⟶ O₂}
    {z : O₂ ⟶ O₃} {w' : O₃ ⟶ O₄} {b : O₄ ⟶ O₅} {q₁ : O₁ ⟶ O₃} {q₂ : O₁ ⟶ O₄} {q₃ : O ⟶ O₄}
    {q₄ : O ⟶ O₅} (h₁ : w ≫ z = q₁) (h₂ : q₁ ≫ w' = q₂) (h₃ : a ≫ q₂ = q₃) (h₄ : q₃ ≫ b = q₄) :
    a ≫ w ≫ z ≫ w' ≫ b = q₄ := by
  subst h₁ h₂ h₃ h₄
  simp only [Category.assoc]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **The composite is one gluing along the upper surface.** -/
theorem exists_gluing_of_handles {S T : ParametrizedSurface} {a b : S.index}
    {G G' : Gluing S a b T} {X X' : SmoothModel S} {Y Y' : SmoothModel T}
    {lS lS' : S.index → C} {l : T.index → C} {V₁ V₁' V₂ V₂' : C}
    [Subsingleton (singularCohomologyB ℝ X.surface.carrier ℝ 1)]
    [Subsingleton (singularCohomologyB ℝ X'.surface.carrier ℝ 1)]
    {E : RibbonDiagramB C (.of (V₁, true)) (.of (V₁', false))}
    {E' : RibbonDiagramB C (.of (V₂', false)) (.of (V₂, true))}
    {R U : DecoratedSurface C} {A : DecoratedCobordism R (X.decorate lS)}
    {B : DecoratedCobordism (X'.decorate lS') U} (f : Morphism T T) {h : DiscHomeo f.perm}
    (hh : Quot.mk _ h = f.isotopyClass)
    {W : DecoratedCobordism (X.decorate lS) (Y.decorate fun i => l (f.perm i))}
    {W' : DecoratedCobordism (Y'.decorate l) (X'.decorate lS')}
    (hA : A.IsAdmissible) (hA0 : A.weight = 0) (hB : B.IsAdmissible) (hB0 : B.weight = 0)
    (hW : IsHandle G X Y E W) (hW' : IsCohandle G' X' Y' E' W') :
    ∃ (d : Y.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Y'.surface.carrier) (hd : Y.Represents Y' h d)
      (N₁ : DecoratedCobordism R (Y.decorate fun i => l (f.perm i)))
      (N₂ : DecoratedCobordism (Y'.decorate l) U) (K : DecoratedCobordism R U)
      (hK : K.IsAdmissible) (j₁ : N₁.toBordismB.carrier → K.toBordismB.carrier)
      (j₂ : N₂.toBordismB.carrier → K.toBordismB.carrier),
      A.IsGluing W N₁ ∧ W'.IsGluing B N₂ ∧
      BordismB.IsGluing (N₁.toBordismB.relabelOut d hd.preserves) N₂.toBordismB K.toBordismB
        j₁ j₂ ∧
      K.weight = f.weight ∧
      K.graph.figure = N₁.graph.figure.map j₁ ⊔ (N₂.graph.figure.map j₂ ⊔
        ((ribbonsOver (bicollar (N₁.toBordismB.relabelOut d hd.preserves) N₂.toBordismB j₁ j₂)
          (Y'.decorate l).marks {0}, ∅) : BordismFigure C K.toBordismB.carrier)) ∧
      (Cob.homMk (S := (⟨R⟩ : Cob (cobordismLaws C))) (T := ⟨X.decorate lS⟩) A hA ≫
          Cob.homMk (T := ⟨Y.decorate fun i => l (f.perm i)⟩) W hW.isAdmissible ≫
          cylinderMor Y Y' f l ≫
          Cob.homMk (S := (⟨Y'.decorate l⟩ : Cob (cobordismLaws C)))
            (T := ⟨X'.decorate lS'⟩) W' hW'.isAdmissible ≫
          Cob.homMk (T := (⟨U⟩ : Cob (cobordismLaws C))) B hB) =
        Cob.homMk (S := (⟨R⟩ : Cob (cobordismLaws C))) (T := ⟨U⟩) K hK := by
  obtain ⟨d, Z, hd, hZ⟩ := exists_cylinder_represents Y Y' h f.weight l
  obtain ⟨N₁, hN₁⟩ := DecoratedCobordism.exists_isGluing A W
  obtain ⟨N₂, hN₂⟩ := DecoratedCobordism.exists_isGluing W' B
  obtain ⟨Q, hQ⟩ := DecoratedCobordism.exists_isGluing N₁ Z
  have hN₁a := hN₁.isAdmissible hA hW.isAdmissible
  have hN₂a := hN₂.isAdmissible hW'.isAdmissible hB
  have hQa := hQ.isAdmissible hN₁a hZ.isAdmissible
  obtain ⟨L, hL, g, hgd⟩ := exists_surfaceIso_withLagrangian
    (S := Y.decorate fun i => l (f.perm i)) (T := Y'.decorate l) d hd.preserves (hd.image_marks l)
  subst hgd
  obtain ⟨nQ, hQ'⟩ := hQ.exists_retarget N₁.weight 0 R.lagrangian R.isLagrangian L hL
    (Y'.decorate l).lagrangian (Y'.decorate l).isLagrangian
  have h₂ := (DecoratedCobordism.IsMappingCylinder.gluing_right (g := g)
    (hZ.1.retarget L hL (Y'.decorate l).lagrangian (Y'.decorate l).isLagrangian)
    hQ').withWeight Q.weight
  let N : DecoratedCobordism R (Y'.decorate l) :=
    { (N₁.retarget R.lagrangian R.isLagrangian L hL N₁.weight).relabelOut g with
      weight := Q.weight }
  have hNa : N.IsAdmissible := hN₁a
  have hQN : Cob.homMk (S := (⟨R⟩ : Cob (cobordismLaws C))) (T := ⟨Y'.decorate l⟩) Q hQa =
      Cob.homMk (S := (⟨R⟩ : Cob (cobordismLaws C))) (T := ⟨Y'.decorate l⟩) N hNa :=
    Cob.homMk_congr (S := (⟨R⟩ : Cob (cobordismLaws C))) (T := ⟨Y'.decorate l⟩) hQa hNa h₂
  obtain ⟨K, hK⟩ := DecoratedCobordism.exists_isGluing N N₂
  have hKa := hK.isAdmissible hNa hN₂a
  have hcomp : (Cob.homMk (S := (⟨R⟩ : Cob (cobordismLaws C))) (T := ⟨X.decorate lS⟩) A hA ≫
      Cob.homMk (T := ⟨Y.decorate fun i => l (f.perm i)⟩) W hW.isAdmissible ≫
      cylinderMor Y Y' f l ≫
      Cob.homMk (S := (⟨Y'.decorate l⟩ : Cob (cobordismLaws C)))
        (T := ⟨X'.decorate lS'⟩) W' hW'.isAdmissible ≫
      Cob.homMk (T := (⟨U⟩ : Cob (cobordismLaws C))) B hB) =
        Cob.homMk (S := (⟨R⟩ : Cob (cobordismLaws C))) (T := ⟨U⟩) K hKa := by
    rw [cylinderMor_eq_homMk f l hh hd hZ]
    exact compose₅ (Cob.homMk_comp hA hW.isAdmissible hN₁a hN₁)
      ((Cob.homMk_comp hN₁a hZ.isAdmissible hQa hQ).trans hQN)
      (Cob.homMk_comp hW'.isAdmissible hB hN₂a hN₂) (Cob.homMk_comp hNa hN₂a hKa hK)
  obtain ⟨Q₁, hQ₁⟩ := DecoratedCobordism.exists_isGluing W Z
  obtain ⟨Q₂, hQ₂⟩ := DecoratedCobordism.exists_isGluing Q₁ W'
  obtain ⟨Q₃, hQ₃⟩ := DecoratedCobordism.exists_isGluing A Q₂
  obtain ⟨Q₄, hQ₄⟩ := DecoratedCobordism.exists_isGluing Q₃ B
  have hQ₁a := hQ₁.isAdmissible hW.isAdmissible hZ.isAdmissible
  have hQ₂a := hQ₂.isAdmissible hQ₁a hW'.isAdmissible
  have hQ₃a := hQ₃.isAdmissible hA hQ₂a
  have hQ₄a := hQ₄.isAdmissible hQ₃a hB
  have heq : Cob.homMk (S := (⟨R⟩ : Cob (cobordismLaws C))) (T := ⟨U⟩) K hKa =
      Cob.homMk (S := (⟨R⟩ : Cob (cobordismLaws C))) (T := ⟨U⟩) Q₄ hQ₄a := by
    rw [← hcomp, cylinderMor_eq_homMk f l hh hd hZ]
    exact compose₅' (Cob.homMk_comp hW.isAdmissible hZ.isAdmissible hQ₁a hQ₁)
      (Cob.homMk_comp hQ₁a hW'.isAdmissible hQ₂a hQ₂) (Cob.homMk_comp hA hQ₂a hQ₃a hQ₃)
      (Cob.homMk_comp hQ₃a hB hQ₄a hQ₄)
  have hweight : K.weight = f.weight := by
    obtain ⟨-, -, -, hw⟩ : K.IsDiffeomorphic Q₄ := Quotient.exact heq
    rw [hw, weight_closed_handles hA0 hB0 hW hW' hQ₁ hQ₂ hQ₃ hQ₄, hZ.2]
  obtain ⟨j₁, j₂, hg, hsupp, hfst, hsnd, -⟩ := id hK
  exact ⟨g.toDiffeomorph, hd, N₁, N₂, K, hKa, j₁, j₂, hN₁, hN₂, hg, hweight,
    DecoratedCobordism.figure_eq_of_isGluing hg hsupp hfst hsnd, hcomp⟩

end BordismPresentation.ModularFunctor

end
