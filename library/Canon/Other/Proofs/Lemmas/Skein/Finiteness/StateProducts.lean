import Canon.Other.Proofs.Lemmas.Skein.BandModel.Realisation
import Canon.Other.Proofs.Lemmas.Skein.ChordCalculus.FiniteType
import Mathlib.Algebra.Algebra.Operations

/-!
# Products of diagrams of bounded weight

The skeins of the diagrams of a band graph with at most a given number of chords span a submodule,
and the products of two such submodules lie in that of the sum of the numbers: the second diagram
is moved onto further strands and the first is put above it.
-/

noncomputable section

open Set Canon.ChordCalculus
open scoped Manifold ContDiff

namespace Canon.Skein.BandModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  (o : ManifoldOrientation I F) (R : Type*) [CommRing R] (A : Rˣ) (G : BandData F)

/-- The span of the skeins of the diagrams with at most `W` chords. -/
def weightSpan (W : ℕ) : Submodule R (SkeinAlgebra o R A) :=
  Submodule.span R (diagramSkein o R A G '' {l | IsState G.sideDisc l ∧ l.length ≤ W})

variable {o R A G}

/-- More chords allow more. -/
theorem weightSpan_mono {a b : ℕ} (h : a ≤ b) : weightSpan o R A G a ≤ weightSpan o R A G b :=
  Submodule.span_mono <| image_mono fun _ hl => ⟨hl.1, hl.2.trans h⟩

variable [T2Space F] (hG : IsBandGraph o G)
include hG

/-- The unit needs no chord. -/
theorem one_mem_weightSpan : (1 : SkeinAlgebra o R A) ∈ weightSpan o R A G 0 :=
  Submodule.subset_span ⟨[], ⟨⟨by simp, by simp, by simp⟩, le_rfl⟩, diagramSkein_nil o R A hG⟩

/-- The product of two diagrams is a diagram with the chords of both. -/
theorem exists_state_mul {l m : List (Port (Fin G.numEdges) × Port (Fin G.numEdges))}
    (hl : IsState G.sideDisc l) (hm : IsState G.sideDisc m) :
    ∃ n, IsState G.sideDisc n ∧ n.length = l.length + m.length ∧
      diagramSkein o R A G n = diagramSkein o R A G l * diagramSkein o R A G m := by
  obtain ⟨M, hlt⟩ : ∃ M, ∀ p ∈ ends l, p.1.2 < M :=
    ⟨(ends l).toFinset.sup (fun p => p.1.2) + 1, fun p hp =>
      Nat.lt_succ_of_le (Finset.le_sup (f := fun p => p.1.2) (List.mem_toFinset.2 hp))⟩
  let f : Fin G.numEdges → ℕ → ℕ := fun _ j => M + j
  have hmono : ∀ b, StrictMonoOn (f b) {j | ((b, j), false) ∈ ends m} :=
    fun _ _ _ _ _ h => Nat.add_lt_add_left h M
  obtain ⟨hst, hends, -⟩ := hm.map_relabel (f := f) fun b => (hmono b).injOn
  set m₂ := m.map (Prod.map (relabel f) (relabel f))
  have hu : IsState G.sideDisc (l ++ m₂) := by
    refine ⟨?_, fun p hp => ?_, fun c hc => (List.mem_append.1 hc).elim (hl.disc_eq c)
      (hst.disc_eq c)⟩
    · rw [ends_append, List.nodup_append]
      refine ⟨hl.nodup, hst.nodup, ?_⟩
      rintro p hp q hq rfl
      rw [hends, List.mem_map] at hq
      obtain ⟨q, -, rfl⟩ := hq
      have := hlt _ hp
      simp [relabel, f] at this
    · rw [ends_append, List.mem_append] at hp ⊢
      exact hp.imp (hl.partner_mem p) (hst.partner_mem p)
  exact ⟨l ++ m₂, hu, by simp [m₂],
    by rw [diagramSkein_append o R A hG hl hst hu, diagramSkein_relabel o R A hG hm f hmono]⟩

/-- Weights add in products. -/
theorem mul_mem_weightSpan {a b : ℕ} {x y : SkeinAlgebra o R A}
    (hx : x ∈ weightSpan o R A G a) (hy : y ∈ weightSpan o R A G b) :
    x * y ∈ weightSpan o R A G (a + b) := by
  suffices h : weightSpan o R A G a * weightSpan o R A G b ≤ weightSpan o R A G (a + b) from
    h (Submodule.mul_mem_mul hx hy)
  rw [weightSpan, weightSpan, Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨_, ⟨l, ⟨hl, hla⟩, rfl⟩, _, ⟨m, ⟨hm, hmb⟩, rfl⟩, rfl⟩
  obtain ⟨n, hn, hlen, e⟩ := exists_state_mul (R := R) (A := A) hG hl hm
  exact Submodule.subset_span ⟨n, ⟨hn, by omega⟩, e⟩

/-- Weights add in products of lists. -/
theorem prod_mem_weightSpan {ι : Type*} (xs : List ι) {x : ι → SkeinAlgebra o R A} {w : ι → ℕ}
    (h : ∀ i ∈ xs, x i ∈ weightSpan o R A G (w i)) :
    (xs.map x).prod ∈ weightSpan o R A G (xs.map w).sum := by
  induction xs with
  | nil => exact one_mem_weightSpan hG
  | cons i xs ih =>
    simpa using mul_mem_weightSpan hG (h i List.mem_cons_self)
      (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

end Canon.Skein.BandModel

end
