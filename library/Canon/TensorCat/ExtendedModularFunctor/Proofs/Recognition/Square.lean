/-
Squares of decorated cobordisms and weighted cylinders that commute exactly.
-/
import Canon.DGGPR.Proofs.StateSpace.Cylinder.Retarget
import Canon.Lemmas.Bordism.CarriedLagrangian
import Canon.Lemmas.DGGPR.LawsHold
import Canon.Lemmas.DGGPR.Universal.Category
import Canon.Lemmas.LinearAlgebra.MaslovCocycle
import Canon.Lemmas.LinearAlgebra.MaslovVanishing
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Cylinder.Weight
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Recognition.Smooth

/-!
# Squares in the category of decorated cobordisms

Let decorated cobordisms carry the Lagrangian subspace of each of their ends to that of the other.
A diffeomorphism of them over diffeomorphisms of the ends, or a homeomorphism as in recognition,
makes a commutative square with the weighted mapping cylinders of the ends, provided the weights
on the two ways round add up equally.  No scalar is left, as all Maslov indices vanish.

## Main results

* `BordismPresentation.ModularFunctor.homMk_square_of_diffeomorph`.
* `BordismPresentation.ModularFunctor.homMk_square_of_homeomorph`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB CategoryTheory MonoidalCategory DGGPR Set

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {R R' S S' : DecoratedSurface C}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The Lagrangian subspace of a decorated surface is isotropic for every cup pairing. -/
theorem isotropic_lagrangian (S : DecoratedSurface C)
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1)}
    (hβ : S.surface.IsCupPairing (p := 1) (q := 1) ℝ β) :
    ∀ a ∈ S.lagrangian, ∀ b ∈ S.lagrangian, β a b = 0 := by
  obtain ⟨γ, hγ, hL⟩ := S.isLagrangian
  rw [ClosedOrientedManifold.IsCupPairing.eq (k := 1) hβ hγ]
  exact hL.1

/-- The cobordism carries the Lagrangian subspace of each end to that of the other. -/
def CarriesLagrangians (M : DecoratedCobordism R S) : Prop :=
  M.toBordismB.pushLagrangian R.lagrangian = S.lagrangian ∧
    M.toBordismB.pullLagrangian S.lagrangian = R.lagrangian

/-- The weight of a gluing of a cobordism that carries the Lagrangian subspaces, to anything
after it, is the sum of the weights. -/
theorem CarriesLagrangians.weight_isGluing_left {M : DecoratedCobordism R S}
    (h : CarriesLagrangians M)
    {N : DecoratedCobordism S S'} {X : DecoratedCobordism R S'} (hX : M.IsGluing N X) :
    X.weight = M.weight + N.weight := by
  obtain ⟨_, _, -, -, -, -, β, hβ, hw⟩ := hX
  rw [hw, h.1, LinearMap.BilinForm.maslovIndexB_eq_zero_of_forall_mem β
    (isotropic_lagrangian S hβ) (fun x hx _ _ _ => hx), sub_zero]

/-- The weight of a gluing of a cobordism that carries the Lagrangian subspaces, to anything
before it, is the sum of the weights. -/
theorem CarriesLagrangians.weight_isGluing_right {N : DecoratedCobordism R R'}
    {M : DecoratedCobordism R' S'} (h : CarriesLagrangians M) {X : DecoratedCobordism R S'}
    (hX : N.IsGluing M X) : X.weight = N.weight + M.weight := by
  obtain ⟨_, _, -, -, -, -, β, hβ, hw⟩ := hX
  have : FiniteDimensional ℝ (singularCohomologyB ℝ R'.surface.carrier ℝ 1) :=
    singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) R'.surface.carrier
  rw [hw, h.2, LinearMap.BilinForm.maslovIndexB_self_right_of_isotropic β _
    (isotropic_lagrangian R' hβ), sub_zero]

variable {f : R.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ R'.surface.carrier}
  {g : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier}
  {A : DecoratedCobordism R R'} {B : DecoratedCobordism S S'} {n k : ℤ}

/-- A diffeomorphism over diffeomorphisms of the ends makes the square with the weighted cylinders
commute, if the gluings along the two ways round it have one weight. -/
theorem homMk_square_of_diffeomorph_of_weight {M : DecoratedCobordism R S}
    {M' : DecoratedCobordism R' S'}
    (hM : M.IsAdmissible) (hM' : M'.IsAdmissible)
    (hf : R.surface.orientation.Preserves R'.surface.orientation f)
    (hfm : MarkedPoint.map f '' R.marks = R'.marks)
    (hg : S.surface.orientation.Preserves S'.surface.orientation g)
    (hgm : MarkedPoint.map g '' S.marks = S'.marks)
    (ψ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ M'.toBordismB.carrier)
    (hψ : M.toBordismB.orientation.Preserves M'.toBordismB.orientation ψ)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × R.surface.carrier, p.1.1 0 < ε →
      ψ (M.toBordismB.inCollar p) = M'.toBordismB.inCollar (p.1, f p.2))
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × S.surface.carrier, p.1.1 0 < ε →
      ψ (M.toBordismB.outCollar p) = M'.toBordismB.outCollar (p.1, g p.2))
    (hfig : M.graph.figure.map ψ = M'.graph.figure)
    (hA : IsWeightedCylinder A f n) (hB : IsWeightedCylinder B g k)
    (hweight : ∀ X Y : DecoratedCobordism R S', M.IsGluing B X → A.IsGluing M' Y →
      X.weight = Y.weight) :
    (Cob.homMk (S := (⟨R⟩ : Cob (cobordismLaws C))) (T := ⟨R'⟩) A hA.isAdmissible ≫
        Cob.homMk (T := ⟨S'⟩) M' hM') =
      Cob.homMk (S := (⟨R⟩ : Cob (cobordismLaws C))) (T := ⟨S⟩) M hM ≫
        Cob.homMk (T := ⟨S'⟩) B hB.isAdmissible := by
  obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isGluing M B
  obtain ⟨Y, hY⟩ := DecoratedCobordism.exists_isGluing A M'
  rw [Cob.homMk_comp hA.isAdmissible hM' (hY.isAdmissible hA.isAdmissible hM') hY,
    Cob.homMk_comp hM hB.isAdmissible (hX.isAdmissible hM hB.isAdmissible) hX]
  refine Cob.homMk_congr _ _ (DecoratedCobordism.IsDiffeomorphic.symm ?_)
  have hw : X.weight = Y.weight := hweight X Y hX hY
  obtain ⟨LR, hLR, f', rfl⟩ := exists_surfaceIso_withLagrangian f hf hfm
  obtain ⟨LS, hLS, g', rfl⟩ := exists_surfaceIso_withLagrangian g hg hgm
  obtain ⟨nX, hX'⟩ :=
    hX.exists_retarget M.weight 0 LR hLR LS hLS S'.lagrangian S'.isLagrangian
  obtain ⟨nY, hY'⟩ := hY.exists_retarget 0 M'.weight LR hLR R'.lagrangian R'.isLagrangian
    S'.lagrangian S'.isLagrangian
  have h₁ := (DecoratedCobordism.IsMappingCylinder.gluing_right (g := g')
    (hB.1.retarget LS hLS S'.lagrangian S'.isLagrangian) hX').withWeight Y.weight
  have h₂ := (DecoratedCobordism.IsMappingCylinder.gluing_left (g := f')
    (hA.1.retarget LR hLR R'.lagrangian R'.isLagrangian) hY').withWeight Y.weight
  have h₃ : ({ (M.retarget LR hLR LS hLS M.weight).relabelOut g' with weight := Y.weight } :
      DecoratedCobordism (R.withLagrangian LR hLR) S').IsDiffeomorphic
      { (M'.retarget R'.lagrangian R'.isLagrangian S'.lagrangian S'.isLagrangian
        M'.weight).relabelIn f' with weight := Y.weight } := by
    obtain ⟨ε, hε, hout⟩ := hout
    exact ⟨ψ, ⟨hψ, hin, ε, hε, fun p hp => (hout (p.1, g'.toDiffeomorph.symm p.2) hp).trans
      (congrArg M'.toBordismB.outCollar
        (Prod.ext rfl (g'.toDiffeomorph.apply_symm_apply p.2)))⟩, hfig, rfl⟩
  obtain ⟨θ, hθ, hfigθ, -⟩ := (h₁.trans h₃).trans h₂.symm
  exact ⟨θ, hθ, hfigθ, hw⟩

/-- **Exact squares.**  A diffeomorphism over diffeomorphisms of the ends of cobordisms that
carry the Lagrangian subspaces makes the square with the weighted cylinders commute. -/
theorem homMk_square_of_diffeomorph {M : DecoratedCobordism R S} {M' : DecoratedCobordism R' S'}
    (hM : M.IsAdmissible) (hM' : M'.IsAdmissible) (hML : CarriesLagrangians M)
    (hML' : CarriesLagrangians M')
    (hf : R.surface.orientation.Preserves R'.surface.orientation f)
    (hfm : MarkedPoint.map f '' R.marks = R'.marks)
    (hg : S.surface.orientation.Preserves S'.surface.orientation g)
    (hgm : MarkedPoint.map g '' S.marks = S'.marks)
    (ψ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ M'.toBordismB.carrier)
    (hψ : M.toBordismB.orientation.Preserves M'.toBordismB.orientation ψ)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × R.surface.carrier, p.1.1 0 < ε →
      ψ (M.toBordismB.inCollar p) = M'.toBordismB.inCollar (p.1, f p.2))
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × S.surface.carrier, p.1.1 0 < ε →
      ψ (M.toBordismB.outCollar p) = M'.toBordismB.outCollar (p.1, g p.2))
    (hfig : M.graph.figure.map ψ = M'.graph.figure)
    (hA : IsWeightedCylinder A f n) (hB : IsWeightedCylinder B g k)
    (hnk : n + M'.weight = M.weight + k) :
    (Cob.homMk (S := (⟨R⟩ : Cob (cobordismLaws C))) (T := ⟨R'⟩) A hA.isAdmissible ≫
        Cob.homMk (T := ⟨S'⟩) M' hM') =
      Cob.homMk (S := (⟨R⟩ : Cob (cobordismLaws C))) (T := ⟨S⟩) M hM ≫
        Cob.homMk (T := ⟨S'⟩) B hB.isAdmissible :=
  homMk_square_of_diffeomorph_of_weight hM hM' hf hfm hg hgm ψ hψ hin hout hfig hA hB
    fun X Y hX hY => by
      rw [hML.weight_isGluing_left hX, hML'.weight_isGluing_right hY, hA.2, hB.2, hnk]

/-- **Squares from homeomorphisms.**  The same with a homeomorphism which is regular along the
graph and matches the ends with the diffeomorphisms up to isotopy. -/
theorem homMk_square_of_homeomorph {M : DecoratedCobordism R S} {M' : DecoratedCobordism R' S'}
    (hM : M.IsAdmissible) (hM' : M'.IsAdmissible) (hML : CarriesLagrangians M)
    (hML' : CarriesLagrangians M')
    (hf : R.surface.orientation.Preserves R'.surface.orientation f)
    (hfm : MarkedPoint.map f '' R.marks = R'.marks)
    (hg : S.surface.orientation.Preserves S'.surface.orientation g)
    (hgm : MarkedPoint.map g '' S.marks = S'.marks)
    (F : M.toBordismB.carrier ≃ₜ M'.toBordismB.carrier)
    (hin : IsEndMatched M.toBordismB.inCollar M'.toBordismB.inCollar F f
      (MarkedPoint.pt '' R.marks))
    (hout : IsEndMatched M.toBordismB.outCollar M'.toBordismB.outCollar F g
      (MarkedPoint.pt '' S.marks))
    (hreg : ∀ x ∈ M.graph.support, (𝓡∂ (2 + 1)).IsInteriorPoint x →
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ F x)
    (hfig : M.graph.figure.map F = M'.graph.figure)
    (hcomp : ∀ x : M.toBordismB.carrier, ¬ (Disjoint (connectedComponent x)
      (range M.toBordismB.inEnd ∪ range M.toBordismB.outEnd)))
    (hA : IsWeightedCylinder A f n) (hB : IsWeightedCylinder B g k)
    (hnk : n + M'.weight = M.weight + k) :
    (Cob.homMk (S := (⟨R⟩ : Cob (cobordismLaws C))) (T := ⟨R'⟩) A hA.isAdmissible ≫
        Cob.homMk (T := ⟨S'⟩) M' hM') =
      Cob.homMk (S := (⟨R⟩ : Cob (cobordismLaws C))) (T := ⟨S⟩) M hM ≫
        Cob.homMk (T := ⟨S'⟩) B hB.isAdmissible := by
  obtain ⟨ψ, hψ, hi, ho, hfigψ⟩ :=
    exists_diffeomorph_over_ends M M' F hf hg hin hout hreg hfig hcomp
  exact homMk_square_of_diffeomorph hM hM' hML hML' hf hfm hg hgm ψ hψ hi ho hfigψ hA hB hnk

end BordismPresentation.ModularFunctor

end
