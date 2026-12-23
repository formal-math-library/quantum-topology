/-
Values of nodes joined by moves.
-/
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.TwoThree.NodeValue
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Node.Ambient
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Node.Connected
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Node.Isotopy
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Node.Reparam
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Node.Value

/-!
# Nodes joined by moves

Each move carries a value forwards; as a node with connected level has a value and only one, a
value is carried backwards too.  So nodes joined by moves have the same values.

## Main results

* `HandleCalculus.HasNodeValue.of_isAmbient`, `HandleCalculus.HasNodeValue.of_isTubeIsotopy`
* `HandleCalculus.hasNodeValue_iff_of_isMove`
* `HandleCalculus.hasNodeValue_iff_of_eqvGen`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold ContDiff
open Canon (SimpleClass qdim gaussSum gaussSumInv)

namespace HandleCalculus

universe w v u

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

section Carried

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [BraidedCategory C] [Canon.RibbonCategory C]
  [Canon.HasScalarEnd_o k (𝟙_ C)] [Fintype (SimpleClass C)]
  [∀ s : SimpleClass C, Canon.HasScalarEnd_o k s.rep] [T2Space M]

/-- A node carried along by flows keeps its value. -/
theorem HasNodeValue.of_isAmbient {u : SimpleClass C → k} {c r : k} {N N' : Cerf.Node M}
    (hN : N.IsRegular) (hN' : N'.IsRegular) {o : Manifold.Orientation (𝓡 4) M} {z : k}
    (h : HasNodeValue u c r N o z) (hA : N.IsAmbient N') : HasNodeValue u c r N' o z := by
  obtain ⟨Y, j, T, F, K, e, hj, hT, hP, rfl⟩ := h
  obtain ⟨j', T', e', hj', hT', hP'⟩ := hP.exists_of_isAmbient hN hN' hj hT hA
  refine ⟨Y, j', T', F, K, e', hj', hT', hP', ?_⟩
  rw [show N'.count = N.count from by simpa using Fintype.card_congr (e'.trans e.symm)]

/-- Nodes with isotopic tubes have the same values. -/
theorem HasNodeValue.of_isTubeIsotopy {u : SimpleClass C → k} {c r : k} {N N' : Cerf.Node M}
    (hN : N.IsRegular) (hN' : N'.IsRegular) {o : Manifold.Orientation (𝓡 4) M} {z : k}
    (h : HasNodeValue u c r N o z) (hI : N.IsTubeIsotopy N') : HasNodeValue u c r N' o z := by
  obtain ⟨Y, j, T, F, K, e, hj, hT, hP, rfl⟩ := h
  obtain ⟨T', e', hj', hT', hP'⟩ := hP.exists_of_isTubeIsotopy hN hN' hj hT hI
  refine ⟨Y, j, T', F, K, e', hj', hT', hP', ?_⟩
  rw [show N'.count = N.count from by simpa using Fintype.card_congr (e'.trans e.symm)]

end Carried

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [Canon.HasScalarEnd_o k (𝟙_ C)]
  [Fintype (SimpleClass C)] [∀ s : SimpleClass C, Canon.HasScalarEnd_o k s.rep]
  [Canon.IsFusionCategory k C] [T2Space M] [CompactSpace M]
  {u : SimpleClass C → k} {c r : k} {o : Manifold.Orientation (𝓡 4) M}
  (hp : gaussSum k C ≠ 0) (hq : gaussSumInv k C ≠ 0)
  (t : SimpleClass C ≃ SimpleClass C) (ht : ∀ s, Nonempty ((t s).rep ≅ (s.repᘁ : C)))
  (hv : ∀ s, qdim k (t s).rep = qdim k s.rep) (hu : ∀ s, u (t s) = u s)
  (hc : ∑ U : SimpleClass C, u U * qdim k U.rep = c) (hc0 : c ≠ 0)
  (hslide : ∀ (N N' : Cerf.Node M), N.IsRegular → N'.IsRegular → N.IsSlide N' → ∀ z,
    HasNodeValue u c r N o z → HasNodeValue u c r N' o z)
  (hbirth : ∀ (N N' : Cerf.Node M), N.IsRegular → N'.IsRegular → N.IsBirthOneTwo N' → ∀ z,
    HasNodeValue u c r N o z → ∃ N'' : Cerf.Node M, N''.IsRegular ∧ N'.IsTubeIsotopy N'' ∧
      HasNodeValue u c r N'' o z)
include hp hq t ht hv hu hc hc0 hslide hbirth

/-- The two nodes of a move have the same values. -/
theorem hasNodeValue_iff_of_isMove {N N' : Cerf.Node M} (h : N.IsMove N') (z : k) :
    HasNodeValue u c r N o z ↔ HasNodeValue u c r N' o z := by
  have fwd : ∀ z, HasNodeValue u c r N o z → HasNodeValue u c r N' o z := by
    intro z hz
    obtain ⟨hN, hN', h | h | h | h | h | h⟩ := h
    · exact hz.of_isAmbient hN hN' h
    · exact hz.of_isTubeIsotopy hN hN' h
    · exact hz.of_isReparam hN hN' t ht hv hu h
    · exact hslide N N' hN hN' h z hz
    · obtain ⟨N'', hN'', hI, hz''⟩ := hbirth N N' hN hN' h.2 z hz
      exact hz''.of_isTubeIsotopy hN'' hN' hI.symm
    · obtain ⟨N'', hN'', hI, hz''⟩ :=
        exists_hasNodeValue_of_isBirthTwoThree hc hc0 hN hN' h o hz
      exact hz''.of_isTubeIsotopy hN'' hN' hI.symm
  refine ⟨fwd z, fun hz => ?_⟩
  obtain ⟨z₀, hz₀⟩ := exists_hasNodeValue h.1
    (isConnected_level_of_isMove h hz.isConnected_level) u c r o
  rwa [(fwd z₀ hz₀).eq hp hq h.2.1 hz] at hz₀

/-- Nodes joined by moves have the same values. -/
theorem hasNodeValue_iff_of_eqvGen {N N' : Cerf.Node M}
    (h : Relation.EqvGen Cerf.Node.IsMove N N') (z : k) :
    HasNodeValue u c r N o z ↔ HasNodeValue u c r N' o z := by
  induction h with
  | rel _ _ h => exact hasNodeValue_iff_of_isMove hp hq t ht hv hu hc hc0 hslide hbirth h z
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

end HandleCalculus

end
