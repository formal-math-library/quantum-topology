/-
The invariant is the value of every node.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Basic
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Main
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.OneTwo.NodeValue
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Factors
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Node.Moves
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Node.Presented
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Premodular
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Presentation.ExistsNode
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Setting
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Slide.KirbyColour
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Slide.NodeSlide
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Value

/-!
# The invariant is the value of every node

A presentation of a closed four-manifold gives a node whose value is the invariant computed from
it.  The moves between nodes keep values and join any two nodes of Morse functions, so the
invariant is the value of every node.

## Main results

* `HandleCalculus.exists_node_hasNodeValue_of_isInvariant`
* `HandleCalculus.hasNodeValue_of_isInvariant`
-/

noncomputable section

open CategoryTheory MonoidalCategory CategoryTheory.Limits TensorCat HandleCalculus
open scoped Manifold ContDiff
open Canon (SpatialFramedLink ClosedOrientedManifold)

namespace Dichromatic

universe w v v' u u'

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsSphericalFusion k C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [Linear k D] [MonoidalCategory D] [BraidedCategory D]
  [RigidCategory D] [Canon.HasScalarEnd_o k (𝟙_ D)] [Fintype (Canon.SimpleClass D)]
  [∀ s : Canon.SimpleClass D, Canon.HasScalarEnd_o k s.rep]
  {θ : 𝟭 D ≅ 𝟭 D} {F : C ⥤ D} [F.Monoidal] [F.Additive] [F.Linear k]
  {W : Type} [TopologicalSpace W] [T2Space W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]
  [IsManifold (𝓡 4) ∞ W] [CompactSpace W] {o : Manifold.Orientation (𝓡 4) W} {z : k}

omit [CharZero k] [F.Additive] [F.Linear k] in
/-- The invariant of a closed four-manifold is the value of some node. -/
theorem _root_.HandleCalculus.exists_node_hasNodeValue_of_isInvariant (hD : IsPremodular k θ)
    (h : IsInvariant k θ F W o z) :
    letI := toOtherRibbonCategory θ hD.2
    ∃ (f : W → ℝ) (N : Cerf.Node W), Canon.IsMorseFunction (𝓡 4) f ∧ Cerf.IsNodeOf f N ∧
      HasNodeValue (fun a => imageKirbyColour k F (otherSimpleClassEquiv a)) (kirbyDim k C)
        (premodularDim k θ * transparentDim k θ F) N o z := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, n, w, m, L, e, d, hw, hP, iC, iD, iB, rfl⟩ := h
  have := hD.1
  have : MonoidalPreadditive D := IsMultitensor.monoidalPreadditiveB k
  have : MonoidalLinear k D := IsMultitensor.monoidalLinear
  let _ := toOtherRibbonCategory θ hD.2
  have : Canon.IsFusionCategory k D := IsFusion.toOtherFusionCategory k D
  have := Abelian.hasFiniteBiproducts (C := D)
  obtain ⟨t, ht, hv, hu⟩ := exists_dualClasses (k := k) (F := F) hD
  have hv' : ∀ s, Canon.qdim k (t s).rep = Canon.qdim k s.rep := fun s => by
    rw [qdim_eq_ribbonScalarDim k hD.2, qdim_eq_ribbonScalarDim k hD.2]
    exact hv s
  set u : Canon.SimpleClass D → k := fun a => imageKirbyColour k F (otherSimpleClassEquiv a)
  set c := kirbyDim k C
  set r := premodularDim k θ * transparentDim k θ F
  obtain ⟨f, N, Y, j, T, G, K, e', hGK, ε, a, hf, hN, hj, hT, hpair, hG, hmodel, hda⟩ :=
    exists_node_of_isDottedPresentation hP
  have key := hasNodeValue_of_spatialModel hj hT hpair hG hGK ε a hmodel hda t ht hv' hu c r
  refine ⟨f, N, hf, hN, ?_⟩
  have hval : linkInvariant k θ F w (e '' d) =
      linkSum (dotWeights d (fun s : Canon.SimpleClass D => Canon.qdim k s.rep) u) L /
        (c ^ ((dᶜ.ncard : ℤ) - d.ncard) * r ^ d.ncard) := by
    have : HasBiproduct fun a : SimpleClass D => a.out := inferInstance
    rw [linkInvariant, kirbyEvaluation_eq_linkSum θ hD.2 F t ht hv hu hw d,
      Set.ncard_image_of_injective d hw.bijective.injective, ← Set.image_compl_eq hw.bijective,
      Set.ncard_image_of_injective dᶜ hw.bijective.injective]
    refine congrArg (fun W' => linkSum W' L / _) (funext fun i => funext fun a => ?_)
    by_cases hi : i ∈ d
    · simp only [dotWeights_of_mem _ _ hi, out_otherSimpleClassEquiv]
      exact (qdim_eq_ribbonScalarDim k hD.2 a.rep).symm
    · simp only [dotWeights_of_not_mem _ _ hi]
      rfl
  rw [hval]
  exact key

/-- The invariant of a closed four-manifold is the value of every node of a Morse function. -/
theorem _root_.HandleCalculus.hasNodeValue_of_isInvariant (hD : IsPremodular k θ)
    (h : IsInvariant k θ F W o z)
    {f : W → ℝ} {N : Cerf.Node W} (hf : Canon.IsMorseFunction (𝓡 4) f) (hN : Cerf.IsNodeOf f N) :
    letI := toOtherRibbonCategory θ hD.2
    HasNodeValue (fun a => imageKirbyColour k F (otherSimpleClassEquiv a)) (kirbyDim k C)
      (premodularDim k θ * transparentDim k θ F) N o z := by
  classical
  obtain ⟨f₀, N₀, hf₀, hN₀, hz⟩ := HandleCalculus.exists_node_hasNodeValue_of_isInvariant hD h
  obtain ⟨-, -, -, ⟨_, hF⟩, hθ, -, -, hc0, hd0, ht0, -⟩ := h
  have := hD.1
  have : MonoidalPreadditive D := IsMultitensor.monoidalPreadditiveB k
  have : MonoidalLinear k D := IsMultitensor.monoidalLinear
  let _ := toOtherRibbonCategory θ hD.2
  have : Canon.IsFusionCategory k D := IsFusion.toOtherFusionCategory k D
  have := Canon.isFiniteSemisimpleSpherical_of_isFusionCategory (k := k) (C := D)
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have : Finite (SimpleClass D) := SimpleClass.finite_of_isFiniteAbelian k D
  let _ : Fintype (SimpleClass D) := Fintype.ofFinite _
  obtain ⟨t, ht, hv, hu⟩ := exists_dualClasses (k := k) (F := F) hD
  have hv' : ∀ s, Canon.qdim k (t s).rep = Canon.qdim k s.rep := fun s => by
    rw [qdim_eq_ribbonScalarDim k hD.2, qdim_eq_ribbonScalarDim k hD.2]
    exact hv s
  set u : Canon.SimpleClass D → k := fun a => imageKirbyColour k F (otherSimpleClassEquiv a)
  obtain ⟨hp, hq⟩ := gaussSum_ne_zero_of_transparent hD fun Y _ hY => hθ Y hY
  refine (hasNodeValue_iff_of_eqvGen hp hq t ht hv' hu (sum_imageKirbyColour_mul_qdim hD hF) hc0
    (fun N₁ N₂ h₁ h₂ hs z hz => hz.of_isSlide h₁ h₂ t ht (u := u) hu
      (fun a ha => absorbs_imageKirbyColour hD hF ha) hs)
    (fun N₁ N₂ h₁ h₂ hb z hz => exists_hasNodeValue_of_isBirthOneTwo t ht (u := u) hu
      (by convert sphericalDim_mul_sum_transparent (F := F) hD) (mul_ne_zero hd0 ht0) h₁ h₂ hb o
      hz)
    (Cerf.areNodesJoined hf₀ hf N₀ N hN₀ hN) _).1 hz

end Dichromatic

end
