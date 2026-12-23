import Canon.Other.Proofs.Lemmas.Manifold.TriangulationSplit
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Components.MultiplicativeValue
import Canon.Other.Proofs.Lemmas.StateSum.SplitStateSum

/-!
# State sums of manifolds that need not be connected

A comparison of the state sum with a multiplicative function of the Reshetikhin–Turaev value
holds of all manifolds as soon as it holds of the connected ones.

## Main results

* `IsMultiplicativeReshetikhinTuraevValue.stateSum_eq_of_connected`.
* `IsMultiplicativeReshetikhinTuraevValue.exists_norm_sq_eq_stateSum`: the case of the squared
  absolute value.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.IsMultiplicativeReshetikhinTuraevValue

open CategoryTheory MonoidalCategory ClosedOrientedManifold

universe w v u w' v' u' i

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [∀ s : SimpleClass C, HasScalarEnd_o k s.rep]
  [Finite (SimpleClass C)] [IsModularCategory k C] {D : k}
  {K : Type w'} [Field K] {A : Type u'} [Category.{v'} A] [Preadditive A] [Linear K A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear K A] [RightRigidCategory A]
  [PivotalCategory A] [IsFiniteSemisimpleSpherical K A]
  {ι : Type i} [Fintype ι] [DecidableEq ι] {J : ι → A} {hJ : IsCompleteSimpleFamily K J}

/-- Let `f` be multiplicative. Suppose the values by surgery exist on connected manifolds and
agree along orientation-preserving homeomorphisms, and that the state sum of every oriented
triangulation of a manifold with a value by surgery is `f` of this value. Then the state sum of
every oriented
triangulation of every manifold is `f` of its value. -/
theorem stateSum_eq_of_connected (hD : D ^ 2 = sphericalDim k C)
    (hex : ∀ Y : ClosedOrientedManifold 3, ConnectedSpace Y.carrier →
      ∃ (N : ClosedOrientedManifold 3) (y : k),
        AreOrientedHomeomorphic N.orientation Y.orientation ∧
          IsReshetikhinTuraevValue k C D N.orientation y)
    (hU : ∀ (N N' : ClosedOrientedManifold 3) (y y' : k),
      AreOrientedHomeomorphic N.orientation N'.orientation →
      IsReshetikhinTuraevValue k C D N.orientation y →
      IsReshetikhinTuraevValue k C D N'.orientation y' → y = y')
    (f : k →* K)
    (hS : ∀ (N : ClosedOrientedManifold 3) (y : k),
      IsReshetikhinTuraevValue k C D N.orientation y →
      ∀ (n : ℕ) (T : OrientedSingularManifold (Fin n))
        (h : geometricRealization T.toAbstractSimplicialComplex ≃ₜ N.carrier),
        T.IsOrientedTriangulation h N.orientation → StateSum.stateSum K T J hJ = f y)
    {M : ClosedOrientedManifold 3} {x : k}
    (hx : IsMultiplicativeReshetikhinTuraevValue k C D M x) {n : ℕ}
    {T : OrientedSingularManifold (Fin n)}
    {h : geometricRealization T.toAbstractSimplicialComplex ≃ₜ M.carrier}
    (hT : T.IsOrientedTriangulation h M.orientation) :
    StateSum.stateSum K T J hJ = f x := by
  revert n x
  refine induction_components (P := fun M => ∀ {x : k},
    IsMultiplicativeReshetikhinTuraevValue k C D M x → ∀ {n : ℕ}
      {T : OrientedSingularManifold (Fin n)}
      {h : geometricRealization T.toAbstractSimplicialComplex ≃ₜ M.carrier},
      T.IsOrientedTriangulation h M.orientation → StateSum.stateSum K T J hJ = f x)
    (fun X hX {x} hx {n T h} _ => ?_) (fun X Y Z hY ih e he {x} hx {n T h} hT => ?_) M
  · have : IsEmpty (Fin n) :=
        ⟨fun v => isEmptyElim (h (T.toOrderedSimplicialComplex.vertexPoint v))⟩
    rw [StateSum.stateSum_of_isEmpty T hJ, eq_one_of_isEmpty hx, map_one]
  have he' : IsTopologicallyOrientationPreserving (Y.disjointUnion Z).orientation X.orientation
      e.toHomeomorph :=
    isTopologicallyOrientationPreserving_of_mdifferentiable (e.mdifferentiable (by simp)) he
  obtain ⟨nY, nZ, a, b, ha, hc, hY', hZ', hTY, hTZ⟩ :=
    (hT.transport e.toHomeomorph.symm he'.homeomorph_symm).exists_parts
  obtain ⟨N, y, hN, hy⟩ := hex Y hY
  obtain ⟨z, hz⟩ := exists_of_connected hD hex Z
  obtain ⟨g, hg⟩ := hN.symm
  have hxy : x = y * z := unique hU hx ((disjointUnion hy hz).of_areOrientedHomeomorphic
    ((hN.disjointUnion (.refl _)).trans ⟨e.toHomeomorph, he'⟩))
  rw [StateSum.stateSum_eq_mul_of_isSplitBy T ha hJ hc,
    hS N y hy _ _ _ (hTY.transport g hg), ih hz hTZ, hxy, map_mul]

/-- If every connected manifold has one value by surgery, depending on its oriented homeomorphism
type only, and the state sums of its oriented triangulations are the squared absolute value, then
every manifold has one value, which depends on its oriented
homeomorphism type only and has the state sum of every oriented triangulation as squared absolute
value. -/
theorem exists_norm_sq_eq_stateSum {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
    [BraidedCategory C] [RibbonCategory C] [∀ s : SimpleClass C, HasScalarEnd_o ℂ s.rep]
    [Finite (SimpleClass C)] [IsModularCategory ℂ C] {D : ℂ}
    {A : Type u'} [Category.{v'} A] [Preadditive A] [Linear ℂ A] [MonoidalCategory A]
    [MonoidalPreadditive A] [MonoidalLinear ℂ A] [RightRigidCategory A] [PivotalCategory A]
    [IsFiniteSemisimpleSpherical ℂ A] {J : ι → A} (hJ : IsCompleteSimpleFamily ℂ J)
    (hD : D ^ 2 = sphericalDim ℂ C)
    (hconn : ∀ Y : ClosedOrientedManifold 3, ConnectedSpace Y.carrier →
      ∃ x, IsReshetikhinTuraevValue ℂ C D Y.orientation x ∧
        (∀ N : ClosedOrientedManifold 3, AreOrientedHomeomorphic Y.orientation N.orientation →
          ∀ y, IsReshetikhinTuraevValue ℂ C D N.orientation y ↔ y = x) ∧
        ∀ (n : ℕ) (T : OrientedSingularManifold (Fin n))
          (h : geometricRealization T.toAbstractSimplicialComplex ≃ₜ Y.carrier),
          T.IsOrientedTriangulation h Y.orientation →
            ∃ hJ : IsCompleteSimpleFamily ℂ J,
              StateSum.stateSum ℂ T J hJ = ((‖x‖ ^ 2 : ℝ) : ℂ))
    (M : ClosedOrientedManifold 3) :
    ∃ x, IsMultiplicativeReshetikhinTuraevValue ℂ C D M x ∧
      (∀ N : ClosedOrientedManifold 3, AreOrientedHomeomorphic M.orientation N.orientation →
        ∀ y, IsMultiplicativeReshetikhinTuraevValue ℂ C D N y ↔ y = x) ∧
      ∀ (n : ℕ) (T : OrientedSingularManifold (Fin n))
        (h : geometricRealization T.toAbstractSimplicialComplex ≃ₜ M.carrier),
        T.IsOrientedTriangulation h M.orientation →
          ∃ hJ : IsCompleteSimpleFamily ℂ J,
            StateSum.stateSum ℂ T J hJ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  have hex : ∀ Y : ClosedOrientedManifold 3, ConnectedSpace Y.carrier →
      ∃ (N : ClosedOrientedManifold 3) (y : ℂ),
        AreOrientedHomeomorphic N.orientation Y.orientation ∧
          IsReshetikhinTuraevValue ℂ C D N.orientation y := fun Y hY =>
    let ⟨y, hy, _⟩ := hconn Y hY
    ⟨Y, y, .refl _, hy⟩
  have hU : ∀ (N N' : ClosedOrientedManifold 3) (y y' : ℂ),
      AreOrientedHomeomorphic N.orientation N'.orientation →
      IsReshetikhinTuraevValue ℂ C D N.orientation y →
      IsReshetikhinTuraevValue ℂ C D N'.orientation y' → y = y' := fun N N' y y' e hy hy' => by
    obtain ⟨x, -, hx, -⟩ := hconn N hy.connectedSpace
    exact ((hx N (.refl _) y).1 hy).trans ((hx N' e y').1 hy').symm
  obtain ⟨x, hx⟩ := exists_of_connected hD hex M
  let f : ℂ →* ℂ :=
    { toFun := fun y => ((‖y‖ ^ 2 : ℝ) : ℂ), map_one' := by simp
      map_mul' := fun a b => by simp [mul_pow] }
  exact ⟨x, hx, fun N e y => ⟨fun hy => unique hU (hy.of_areOrientedHomeomorphic e.symm) hx,
      fun hy => hy ▸ hx.of_areOrientedHomeomorphic e⟩,
    fun n T h hT => ⟨hJ, stateSum_eq_of_connected hD hex hU f
      (fun N y hy n T h hT => by
        obtain ⟨x, -, hu, hs⟩ := hconn N hy.connectedSpace
        obtain ⟨hJ', h'⟩ := hs n T h hT
        rw [(hu N (.refl _) y).1 hy]
        exact h')
      hx hT⟩⟩

end Canon.IsMultiplicativeReshetikhinTuraevValue

end
