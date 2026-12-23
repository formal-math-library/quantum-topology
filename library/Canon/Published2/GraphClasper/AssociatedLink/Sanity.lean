/-
Tests for the maps that carry a framed link onto the framed link of a graph clasper.
-/
import Canon.Lemmas.Clasper.SurgeryLink
import Canon.Lemmas.Clasper.SurgeryTube
import Canon.Lemmas.Links2.FramedLinks.TubeField
import Canon.Published2.GraphClasper.AssociatedLink

/-!
# Tests for the framed link of a graph clasper as an image

Every graph clasper in a 3-manifold has an associated framed link, which the identity carries onto
itself.  A framed link that is carried onto the link of a clasper has two components for each edge,
its image does not meet the link for which the clasper is a clasper, and the map neither collapses
the framing nor winds a component twice around its image.
-/

namespace Published2.GraphClasper.AssociatedLinkSanity

open Clasper Set
open scoped Manifold ContDiff

section Three

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
  {γ : Set M}

/-- Every graph clasper in a 3-manifold has an associated framed link in the manifold. -/
theorem exists_carriesToLink_id (G : Clasper.GraphClasper o γ) :
    ∃ (n : ℕ) (L : Knot.Link (𝓡 3) M n) (ν : Fin n → ℝ → TangentBundle (𝓡 3) M)
      (e : Fin n ≃ Fin G.numEdges × Bool), CarriesToLink G L ν e id := by
  obtain ⟨N, κ, hκ, n, e, L, T, hT, -⟩ := G.exists_isSurgeryTube_tube
  have hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T i) := fun i => by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact T.contMDiff i
  have hinj : ∀ i p, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p) := fun i p => by
    have h := T.mfderiv_injective i p
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  have hν := FramedLinks.isNormalFraming_of_solidTori hsm T.periodic (fun i t => hinj i _) T.core
  refine ⟨n, L, _, e, hν, injOn_id _, N, κ, hκ, fun i => ⟨?_, fun t s h => ⟨0, 1, one_ne_zero, ?_⟩⟩⟩
  · rw [image_id, ← hT i]
    exact congrArg range (funext fun t => (T.core i t).symm)
  · have h' : T i (t, 0) = T i (s, 0) := (T.core i t).trans (h.trans (congrFun (hT i) _).symm)
    obtain ⟨-, -, k, hk⟩ := T.injective h'
    have h1 := (hν i).1.int_mul k s
    rw [show s + k * (2 * Real.pi) = t by linarith] at h1
    rw [tangentMap_id, ← hT i, Complex.ofReal_one]
    exact h1

end Three

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] {o : Manifold.Orientation I M} {γ : Set M} {n : ℕ}
  {G : Clasper.GraphClasper o γ} {L : Knot.Link I' M' n} {ν : Fin n → ℝ → TangentBundle I' M'}
  {e : Fin n ≃ Fin G.numEdges × Bool} {f : M' → M}

/-- A framed link that is carried onto the link of a clasper has two components for each edge. -/
theorem eq_two_mul_numEdges (_ : CarriesToLink G L ν e f) : n = G.numEdges * 2 := by
  simpa using Fintype.card_congr e

/-- The image of the framed link does not meet the link for which the clasper is a clasper. -/
theorem apply_notMem (h : CarriesToLink G L ν e f) (i : Fin n) (t : ℝ) : f (L i t) ∉ γ := by
  obtain ⟨-, -, N, κ, hκ, h⟩ := h
  obtain ⟨s, hs⟩ := (h i).1.subset (mem_image_of_mem f (mem_range_self t))
  exact hs ▸ hκ.apply_notMem (e i) s (by simp)

/-- The map does not collapse the framing. -/
theorem tangentMap_ne_zero (h : CarriesToLink G L ν e f) (i : Fin n) (t : ℝ) :
    (tangentMap I' I f (ν i t)).2 ≠ 0 := by
  obtain ⟨-, -, N, κ, hκ, h⟩ := h
  obtain ⟨s, hs⟩ := (h i).1.subset (mem_image_of_mem f (mem_range_self t))
  obtain ⟨a, b, hb, hab⟩ := (h i).2 t s hs.symm
  obtain ⟨A, hA, -⟩ := hκ.isFramedTubes.2.2.1 (e i) (s, 0) ⟨mem_univ _, by simp⟩
  rw [hab]
  intro h0
  have h1 : A ((a, (b : ℂ)) : ℝ × ℂ) = 0 := (hA _).trans h0
  have h2 := A.injective (h1.trans (map_zero A).symm)
  exact hb (Complex.ofReal_eq_zero.1 (congrArg Prod.snd h2))

/-- A map that winds a component twice around its image does not carry the framed link onto the link
of a clasper. -/
theorem not_carriesToLink_of_apply_add_pi (i : Fin n)
    (hf : ∀ t, f (L i (t + Real.pi)) = f (L i t)) : ¬ CarriesToLink G L ν e f := fun h => by
  have hmem : ∀ t, L i t ∈ L.carrier := fun t => mem_iUnion.2 ⟨i, mem_range_self t⟩
  obtain ⟨-, k, hk⟩ := L.injective (h.2.1 (hmem _) (hmem _) (hf 0))
  have h1 : (1 : ℝ) = ((k * 2 : ℤ) : ℝ) := by
    push_cast
    exact mul_right_cancel₀ Real.pi_ne_zero (by linarith)
  have h2 : 1 = k * 2 := by exact_mod_cast h1
  omega

end Published2.GraphClasper.AssociatedLinkSanity
