import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.ProbeBandRelation
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.VertexBox
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.VertexDrawing

/-!
# Removing one vertex from the probes

With all edges cut by their colours the probes at one vertex are a graph in the box of its sheet.
Its value is, up to a non-zero scalar, the pairing of the two morphisms at the vertex, and this
scalar times the probes without the vertex is the class of the probes with it.

## Main statements

* `Canon.Skein.SkeinColours.exists_vertex_relation`: the relation at a vertex.
-/

noncomputable section

open Set Function TensorProduct
open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory

namespace Canon.Skein

open RibbonExamples (Space)
open RibbonSkeinModule (classOver)
open ProbeLayout

universe w v u

section Cube

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- A picture all whose points lie in a region is its own part there. -/
private lemma restrict_eq_self {P : SpacePicture κ Coupon} {U : Set Space} (h : P.points ⊆ U) :
    P.restrict U = P := by
  have h0 : (0 : ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ) 1 := left_mem_Icc.2 zero_le_one
  refine Prod.ext (sep_eq_self_iff_mem_true.2 fun d hd => ?_)
    (sep_eq_self_iff_mem_true.2 fun c hc => ⟨⟨0, h0⟩, ?_⟩)
  · exact h (.inl ⟨d, hd, rfl⟩)
  · exact h (.inr (mem_biUnion hc ⟨⟨0, h0⟩, rfl⟩))

/-- The factors that take the box of a sheet to the cube. -/
private abbrev toCubeScale (n : ℕ) : Fin 3 → ℝ := ![2 / ((n : ℝ) + 3), 2 / ((n : ℝ) + 8), 1]

/-- The shift that takes the middle of the box of a sheet to the origin. -/
private abbrev toCubeShift (n : ℕ) : Space :=
  !₂[(1 - (n : ℝ)) / ((n : ℝ) + 3), -(n : ℝ) / ((n : ℝ) + 8), 0]

/-- The box of a sheet and the cube are moved to each other. -/
private lemma axisAffine_toCube (n : ℕ) (z : Space) :
    axisAffine (vertexScale n) (vertexCentre n) (axisAffine (toCubeScale n) (toCubeShift n) z) =
      z := by
  have h3 : (n : ℝ) + 3 ≠ 0 := by positivity
  have h8 : (n : ℝ) + 8 ≠ 0 := by positivity
  ext i
  fin_cases i <;>
    simp [axisAffine, vertexScale, vertexCentre, toCubeScale, toCubeShift] <;>
    field_simp <;> ring

/-- The box of a sheet lies between the top and the bottom of the cube. -/
private lemma toCube_slab (n : ℕ) {z : Space} (hz : z ∈ vertexBox n) :
    axisAffine (toCubeScale n) (toCubeShift n) z 1 ∈ Icc (-1 : ℝ) 1 := by
  obtain ⟨-, -, h1, h2, -⟩ := hz
  have h8 : (0 : ℝ) < (n : ℝ) + 8 := by positivity
  have e : axisAffine (toCubeScale n) (toCubeShift n) z 1 = (2 * z 1 - n) / ((n : ℝ) + 8) := by
    simp [axisAffine, toCubeScale, toCubeShift]
    ring
  rw [e, mem_Icc, le_div_iff₀ h8, div_le_iff₀ h8]
  exact ⟨by linarith, by linarith⟩

end Cube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {Vertex Edge : Type} [Finite Vertex] [Finite Edge]
  {endPoint : Edge × Bool → Vertex} {low : Set M}
  {R : Type w} [CommRing R] {K : Type*} [Field K] [Algebra R K]
  {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  [BraidedCategory V] [RibbonCategory V] [Preadditive V] [Linear R V]

/-- The relation in the cube of one vertex. -/
private theorem classOver_graph_vertex {P : ProbeCharts o endPoint low}
    (B : ProbeBoxes P V (CouponColour V)) (v : Vertex) {S : Set Vertex} (hv : v ∉ S)
    {ps : List (PortBox (CouponColour V))} {high : CouponColour V [] (ps.map PortBox.highEnd)}
    {lowC : CouponColour V (ps.map PortBox.lowEnd) []}
    (hps : (P.ends v).map B.portBox = ps)
    (hhigh : (⟨_, _, B.high v⟩ : CouponLabel V (CouponColour V)) = ⟨_, _, high⟩)
    (hlow : (⟨_, _, B.lowBox v⟩ : CouponLabel V (CouponColour V)) = ⟨_, _, lowC⟩) {z : R}
    (hval : (vertexDiagram ps high lowC).eval id (fun _ _ f => f) = z • 𝟙 (𝟙_ V)) :
    classOver o R K (B.graph (.cutAll endPoint (insert v S))) =
      algebraMap R K z • classOver o R K (B.graph (.cutAll endPoint S)) := by
  have hn : ps.length = P.degree v := by simp [← hps, ProbeCharts.ends]
  set n := P.degree v with hn'
  set SP : SpacePicture V (CouponColour V) :=
    stepPicture (sheetStrand ps) (sheetSquare ps ⟨_, _, high⟩ ⟨_, _, lowC⟩) with hSP
  have hbox : SP.points ⊆ vertexBox n := by
    have := B.points_sheet_subset v
    rw [hps, hhigh, hlow] at this
    exact this
  have hsheet := P.isPositiveEmbedding_sheet v
  have hA : ContDiff ℝ ∞ (axisAffine (toCubeScale n) (toCubeShift n)) :=
    (axisScale _).contDiff.add contDiff_const
  have hmap : ((((SP.map (axisAffine (toCubeScale n) (toCubeShift n)) :
      SpacePicture V (CouponColour V)).restrict {z | z 1 ∈ Icc (-1 : ℝ) 1}).map
        (P.sheet v ∘ axisAffine (vertexScale n) (vertexCentre n))) :
          RibbonPicture V (CouponColour V) I M) = SP.map (P.sheet v) := by
    rw [RibbonPicture.restrict_map, restrict_eq_self
      (U := axisAffine (toCubeScale n) (toCubeShift n) ⁻¹' {z | z 1 ∈ Icc (-1 : ℝ) 1})
      (fun z hz => toCube_slab n (hbox hz)),
      RibbonPicture.map_map _ (hA.contMDiff.mdifferentiable (by simp))
        ((hsheet.comp_axisAffine (vertexScale_pos n) _).2.1.mdifferentiable (by simp))]
    exact congrArg SP.map (funext fun z => congrArg (P.sheet v) (axisAffine_toCube n z))
  have hins : (B.picture (.cutAll endPoint (insert v S))).restrict (P.sheet v '' vertexBox n) =
      SP.map (P.sheet v) := by
    rw [B.restrict_picture_vertex v (mem_insert v S), hps, hhigh, hlow, restrict_eq_self hbox]
  have hdraw : IsDrawing ((SP.map (axisAffine (toCubeScale n) (toCubeShift n)) :
      SpacePicture V (CouponColour V)).restrict {z | z 1 ∈ Icc (-1 : ℝ) 1})
      (vertexDiagram ps high lowC) := by
    simpa only [toCubeScale, toCubeShift, ← hn] using isDrawing_vertex ps high lowC
  have hagree := B.graphAgreesWith_vertex v (B.restrict_picture_vertex_compl v S)
    (hins.trans hmap.symm) (coord_one_ne_zero _ _
      (fun i => by fin_cases i <;> simp [toCubeScale] <;> positivity) _ _)
  have hempty := B.graphAgreesWith_vertex v (S := S) (P' := (∅, ∅)) rfl
    ((B.restrict_picture_absent hv).trans
      (Prod.ext (image_empty _).symm (image_empty _).symm)) fun d hd => absurd hd (notMem_empty d)
  have := sum_smul_classOver_eq_smul (K := K) (n := 1)
    (hsheet.comp_axisAffine (vertexScale_pos n) (vertexCentre n))
    (d := fun _ => vertexDiagram ps high lowC) (d₀ := ⟨[], rfl⟩) (w := fun _ => (1 : R))
    (z := z) (fun _ => ⟨hdraw, hagree⟩) ⟨isDrawing_empty, hempty⟩
    (by
      rw [Fin.sum_univ_one, one_smul, hval]
      exact congrArg (z • ·) (SlicedTangle.eval_id id _ []).symm)
  simpa using this

namespace SkeinColours

variable [IsDomain R] [MonoidalPreadditive V] [MonoidalLinear R V]
  (P : ProbeCharts o endPoint low) (C : SkeinColours V R)

/-- With all edges cut by the colours of `x`, a vertex whose two morphisms compose to a scalar can
be removed at the cost of this scalar and a non-zero factor of the colours at it. -/
theorem exists_vertex_relation (x : Edge → C.Colour) (v : Vertex) :
    ∃ r : R, r ≠ 0 ∧ ∀ (W : Edge → V) (f : ∀ e, W e ⟶ W e)
      (φ : ∀ v, 𝟙_ V ⟶ C.lineObject (C.probeLine P x v))
      (ψ : ∀ v, C.lineObject (C.probeLine P x v) ⟶ 𝟙_ V),
      ψ v ∈ C.invariants (C.probeLine P x v) → ∀ κ : R, φ v ≫ ψ v = κ • 𝟙 (𝟙_ V) →
      ∀ S : Set Vertex, v ∉ S →
        classOver o R K ((C.probeBoxes P x x W f φ ψ).graph (.cutAll endPoint (insert v S))) =
          algebraMap R K (r * κ) •
            classOver o R K ((C.probeBoxes P x x W f φ ψ).graph (.cutAll endPoint S)) := by
  obtain ⟨r, hr, heval⟩ := C.exists_eval_vertexDiagram (C.probeLine P x v)
  refine ⟨r, hr, fun W f φ ψ hψ κ hκ S hv => ?_⟩
  set B := C.probeBoxes P x x W f φ ψ with hB
  have hps : (P.ends v).map B.portBox = (C.probeLine P x v).map C.portBox := by
    simp [probeLine, List.map_map, Function.comp_def, hB, C.portBox_probeBoxes P x W f φ ψ]
  have hline : (P.ends v).map (fun a => (C.obj (x a.1), a.2)) =
      (C.probeLine P x v).map C.lineEnd := (C.map_probeLine P x v).symm
  have e₁ : ((C.probeLine P x v).map C.portBox).map PortBox.highEnd =
      (C.probeLine P x v).map C.lineEnd :=
    (List.map_map ..).trans (List.map_congr_left fun a _ => (C.ends_portBox a).1)
  have e₂ : ((C.probeLine P x v).map C.portBox).map PortBox.lowEnd =
      (C.probeLine P x v).map C.lineEnd :=
    (List.map_map ..).trans (List.map_congr_left fun a _ => (C.ends_portBox a).2)
  have hlabel : ∀ {s s' t t' : List (TangleEnd V)} (g : CouponColour V s t)
      (g' : CouponColour V s' t'),
      s = s' → t = t' → HEq g g' →
        (⟨s, t, g⟩ : CouponLabel V (CouponColour V)) = ⟨s', t', g'⟩ := by
    intro s s' t t' g g' hs ht hg
    cases hs
    cases ht
    cases hg
    rfl
  let high : CouponColour V [] (((C.probeLine P x v).map C.portBox).map PortBox.highEnd) :=
    φ v ≫ eqToHom (congrArg (endsObject id) e₁.symm)
  let lowC : CouponColour V (((C.probeLine P x v).map C.portBox).map PortBox.lowEnd) [] :=
    eqToHom (congrArg (endsObject id) e₂) ≫ ψ v
  refine classOver_graph_vertex B v hv hps (high := high) (lowC := lowC) ?_ ?_ ?_
  · exact hlabel _ _ rfl (hline.trans e₁.symm) ((comp_eqToHom_heq _ _).trans
      (comp_eqToHom_heq (φ v) _).symm)
  · exact hlabel _ _ (hline.trans e₂.symm) rfl ((eqToHom_comp_heq _ _).trans
      (eqToHom_comp_heq (ψ v) _).symm)
  · rw [heval (φ v) (ψ v) hψ high lowC (comp_eqToHom_heq _ _) (eqToHom_comp_heq _ _), hκ,
      smul_smul]

end SkeinColours

end Canon.Skein

end
