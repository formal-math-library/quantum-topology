import Canon.Other.Proofs.Lemmas.Skein.Finiteness.GraphModels
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.Colours
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.Criterion

/-!
# Finiteness of skein modules of ribbon categories from two graph models

The criterion of fixed shapes, applied to two thickened graphs whose sizes are measured by their
numbers of coloured states: the states of the second are colourings of one shape and span, those
of the first are told apart by colourings of one shape off the graph.

## Main definitions

* `Canon.Skein.GraphModel.HasColourSpanning`, `Canon.Skein.GraphModel.HasColourProbes`.

## Main statements

* `Canon.Skein.GraphModel.finite_ribbonSkeinModule`: finiteness from two graph models.
-/

noncomputable section

open Set Function Submodule TensorProduct
open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory

namespace Canon.Skein

universe w v u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M}
  {R : Type w} [CommRing R] (K : Type*) [Field K] [Algebra R K]
  {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  [BraidedCategory V] [RibbonCategory V] [Preadditive V] [Linear R V]

omit [BraidedCategory V] [RibbonCategory V] in
/-- More levels give more states. -/
lemma graphStateCount_mono {C : Type} {obj : C → V} (proj : ∀ a, obj a ⟶ obj a)
    {colours : ℕ → Finset C} (hcol : Monotone colours) {Vertex Edge : Type} [Fintype Vertex]
    [Fintype Edge] (ends : Vertex → List (Edge × Bool)) :
    Monotone (graphStateCount R proj colours ends) := by
  classical
  intro a b hab
  let f : (Edge → colours a) → (Edge → colours b) := fun c e => ⟨(c e : C), hcol hab (c e).2⟩
  have hf : Injective f := fun c c' h =>
    funext fun e => Subtype.ext (Subtype.ext_iff.1 (congrFun h e) :)
  let F : (Edge → colours b) → ℕ := fun c =>
    ∏ v, endsRank R proj ((ends v).map fun x => ((c x.1 : C), x.2))
  have ha : ∑ c ∈ Finset.univ.image f, F c = graphStateCount R proj colours ends a := by
    rw [Finset.sum_image hf.injOn, graphStateCount]
  rw [← ha, graphStateCount]
  exact (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans_eq
    (Finset.sum_congr (Finset.ext fun _ => by simp) fun _ _ => rfl)

namespace GraphModel

variable (Γ : GraphModel o) (C : SkeinColours V R)

/-- The states span: for each level finitely many colourings of one shape in the thickening, of
linearly bounded level and at most as many as there are states at such a level, span the
colourings of each shape up to that level. -/
def HasColourSpanning : Prop :=
  ∃ ends : Γ.Vertex → List (Γ.Edge × Bool),
    (∀ v, (ends v).Nodup ∧ ∀ a, a ∈ ends v ↔ Γ.endPoint a = v) ∧
    ∃ (n : ℕ) (Z : ClosedEmbeddedRibbonGraph (Fin n) (fun _ _ => PUnit.{1}) I Γ.regionOpens) (c : ℕ)
      (S : ℕ → Set (ClosedEmbeddedRibbonGraph V (CouponColour V) I Γ.regionOpens)),
      (∀ N, (S N).Finite ∧
        (S N).ncard ≤ graphStateCount R C.proj C.colours ends (c * (N + 1))) ∧
      (∀ N, ∀ z ∈ S N, Z.IsColouring C.lvl (c * (N + 1)) z) ∧
      SpansShapes o R K Γ.regionOpens C.lvl S

/-- The states are told apart: colourings of one shape off the graph tell apart as many graphs
near it as there are states, at each level. -/
def HasColourProbes : Prop :=
  ∃ ends : Γ.Vertex → List (Γ.Edge × Bool),
    (∀ v, (ends v).Nodup ∧ ∀ a, a ∈ ends v ↔ Γ.endPoint a = v) ∧
    ∃ (n : ℕ) (Y : ClosedEmbeddedRibbonGraph (Fin n) (fun _ _ => PUnit.{1}) I Γ.regionOpens),
      Disjoint (pieceGraph Y).1.image Γ.spine ∧
      HasShapeProbes o R K Γ.regionOpens Γ.spine C.lvl Y
        (graphStateCount R C.proj C.colours ends)

variable {Γ} {C} {K}

/-- Two connected graph models of which the second has no larger genus, with compact sets off the
first graph movable into the second thickening and the graphs off the first graph spanning, make
the skein module of a ribbon category finite-dimensional, given that states span and are told
apart. -/
theorem finite_ribbonSkeinModule [T2Space M] (Γ₁ Γ₂ : GraphModel o)
    (hd : Disjoint Γ₁.closedRegion Γ₂.closedRegion)
    (h₁ : Γ₁.IsConnectedGraph) (h₂ : Γ₂.IsConnectedGraph) (hg : Γ₂.genus ≤ Γ₁.genus)
    (hoff : span R (RibbonSkeinModule.mk (V := V) o R '' {T | Disjoint T.1.image Γ₁.spine}) = ⊤)
    (hcarry : ∀ C', IsCompact C' → Disjoint C' Γ₁.spine → ∃ g : ℝ → M → M,
      ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × M => g p.1 p.2) ∧ (∀ s, Injective (g s)) ∧
      (∀ s p, Injective (mfderiv I I (g s) p)) ∧ g 0 = id ∧
      (∀ s, g s '' Γ₁.spine = Γ₁.spine) ∧ g 1 '' C' ⊆ Γ₂.region)
    (hspan : Γ₂.HasColourSpanning K C) (hprobe : Γ₁.HasColourProbes K C) :
    Module.Finite K (K ⊗[R] RibbonSkeinModule o R V) := by
  obtain ⟨e₂, he₂, n₂, Z, c, S, hS, hSZ, hspan'⟩ := hspan
  obtain ⟨e₁, he₁, n₁, Y, hY, hP⟩ := hprobe
  have := h₁.1
  have := h₂.1
  refine finite_of_shapes (U₁ := Γ₁.regionOpens) (U₂ := Γ₂.regionOpens)
    (hd.mono Γ₁.region_subset_closedRegion Γ₂.region_subset_closedRegion) Γ₁.spine_subset_region
    hoff hcarry C.lvl Y hY hP Z (fun N => (hS N).1)
    (D₂ := fun N => graphStateCount R C.proj C.colours e₂ (c * (N + 1))) (fun N => (hS N).2) hSZ
    hspan' (C.one_le_stateCount Γ₁.endPoint e₁ he₁) fun k => ?_
  obtain ⟨D, hD⟩ := C.exists_frequently_stateCount_le Γ₁.endPoint Γ₂.endPoint e₁ e₂ he₁ he₂
    h₁.2 h₂.2 (by simp only [genus] at hg; omega) (c * (k + 1))
  refine ⟨D, fun n => ?_⟩
  obtain ⟨m, hm, hmD⟩ := hD n
  refine ⟨m, hm, le_trans (graphStateCount_mono C.proj C.colours_mono e₂ ?_) hmD⟩
  calc c * (k * (m + 1) + 1) ≤ c * ((k + 1) * (m + 1)) := Nat.mul_le_mul_left c (by
        rw [add_mul, one_mul]; omega)
    _ = c * (k + 1) * (m + 1) := (mul_assoc _ _ _).symm

end GraphModel

end Canon.Skein

end
