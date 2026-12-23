import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.BandDrawings
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.ProbeBand
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.ProbeColours
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.ProbeSums

/-!
# The relation at a band

A combination of loops that has at a pair of colours the value of a multiple of the cut trades, in
every graph of probes, the loops around that band for the cut.

## Main statements

* `Canon.Skein.SkeinColours.sum_classOver_eq_smul_band`: the relation.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory

namespace Canon.Skein

open RibbonExamples (Space)
open RibbonSkeinModule (classOver)
open ProbeLayout

universe w v u

/-- The factors that take the box of a band to the cube. -/
def cubeScale : Fin 3 → ℝ := ![16, 64 / 255, 1 / 2]

/-- The two scalings undo each other. -/
lemma axisAffine_bandScale_cubeScale :
    axisAffine bandScale 0 ∘ axisAffine cubeScale 0 = id := by
  ext p i
  fin_cases i <;> simp [bandScale, cubeScale]
  ring

/-- The box is the preimage of the closed cube. -/
lemma preimage_cubeScale : axisAffine cubeScale 0 ⁻¹' closedBox = bandBox := by
  ext p
  simp only [bandBox, mem_preimage, closedBox, mem_ofPred_eq, Fin.forall_fin_succ, axisAffine_apply,
    cubeScale, IsEmpty.forall_iff, and_true]
  norm_num [abs_mul, show (![16, 64 / 255, 1 / 2] : Fin 3 → ℝ) 2 = 1 / 2 from rfl]
  constructor <;> rintro ⟨a, b, c⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

/-- What a drawing shows in the slab lies in the closed cube. -/
lemma restrict_slab_eq {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
    {Q : SpacePicture κ Coupon} {s t : List (TangleEnd κ)} {d : SlicedTangle κ Coupon s t}
    (h : IsDrawing (Q.restrict {z | z 1 ∈ Icc (-1 : ℝ) 1}) d) :
    Q.restrict {z | z 1 ∈ Icc (-1 : ℝ) 1} = Q.restrict closedBox := by
  have hc : ∀ z ∈ (Q.restrict {z | z 1 ∈ Icc (-1 : ℝ) 1}).points, z ∈ closedBox := by
    intro z hz i
    obtain ⟨h0, h1, h2⟩ := h.1 z hz
    fin_cases i <;> [exact h0.le; exact h1; exact h2.le]
  refine Prod.ext (Set.ext fun x => ⟨fun hx => ⟨hx.1, hc _ (.inl ⟨x, hx, rfl⟩)⟩,
    fun hx => ⟨hx.1, abs_le.1 (hx.2 1)⟩⟩) (Set.ext fun c => ⟨?_, ?_⟩)
  · rintro ⟨hQ, p, hp⟩
    exact ⟨hQ, p, hc _ (.inr (mem_iUnion₂.2 ⟨c, ⟨hQ, p, hp⟩, p, rfl⟩))⟩
  · rintro ⟨hQ, p, hp⟩
    exact ⟨hQ, p, abs_le.1 (hp 1)⟩

/-- Ribbons of step strands are nowhere level. -/
lemma coord_one_ne_zero {ι κι κ : Type*} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
    (S : ι → StepStrand κ) (Q : κι → FlatSquare κ Coupon) {a : Fin 3 → ℝ} (ha : ∀ i, 0 < a i)
    (b : Space) (U : Set Space) :
    ∀ d ∈ (((stepPicture S Q).map (axisAffine a b) : SpacePicture κ Coupon).restrict U).ribbons,
      |d.framed.proj 1| = 1 → coord 1 d.direction ≠ 0 := by
  rintro d ⟨hd, -⟩ -
  rw [map_stepPicture S Q ha] at hd
  obtain ⟨i, t, ht, r, hr, rfl⟩ := (mem_ribbons_stepPicture _ _).1 hd
  have hr' : ((S i).rescale ha b).rate ≠ 0 := fun h => by
    have := ((S i).rescale ha b).rate_pos
    rw [h] at this
    cases ((S i).rescale ha b).up <;> simp at this
  show (r • ((S i).rescale ha b).rate • ((S i).rescale ha b).slope _ : Space) 1 ≠ 0
  simp [StepStrand.slope, hr.ne', hr']

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {Vertex Edge : Type} {endPoint : Edge × Bool → Vertex}
  {low : Set M} {P : ProbeCharts o endPoint low}

/-- A picture drawn in the cube and carried by a band in its part of the box. -/
lemma map_band_drawing {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
    (e : Edge) (Q : SpacePicture κ Coupon) {s t : List (TangleEnd κ)}
    {d : SlicedTangle κ Coupon s t}
    (hd₀ : IsDrawing ((Q.map (axisAffine cubeScale 0) : SpacePicture κ Coupon).restrict
      {z | z 1 ∈ Icc (-1 : ℝ) 1}) d) :
    ((((Q.map (axisAffine cubeScale 0) : SpacePicture κ Coupon).restrict
        {z | z 1 ∈ Icc (-1 : ℝ) 1})).map
          (P.band e ∘ axisAffine bandScale 0) : RibbonPicture κ Coupon I M) =
      (Q.restrict bandBox).map (P.band e) := by
  have hd : ∀ a : Fin 3 → ℝ, MDifferentiable (𝓡 3) (𝓡 3) (axisAffine a 0) := fun a =>
    (((axisScale a).contDiff (n := ⊤)).add contDiff_const).contMDiff.mdifferentiable
      (by simp : (⊤ : WithTop ℕ∞) ≠ 0)
  rw [restrict_slab_eq hd₀, RibbonPicture.restrict_map, preimage_cubeScale,
    RibbonPicture.map_map _ (hd _)
      (((P.isPositiveEmbedding_band e).2.1.mdifferentiable (by simp)).comp (hd _)), comp_assoc,
    axisAffine_bandScale_cubeScale, comp_id]

variable {R : Type w} [CommRing R] {V : Type u} [Category.{v} V] [MonoidalCategory V]
  [RightRigidCategory V] [BraidedCategory V] [RibbonCategory V] [Preadditive V] [Linear R V]

namespace SkeinColours

variable (C : SkeinColours V R) (P)

/-- Probes whose loops with their coupons are given together. -/
abbrev loopBoxes (x y : Edge → C.Colour) (L : Edge → Σ W : V, W ⟶ W)
    (φ : ∀ v, 𝟙_ V ⟶ C.lineObject (C.probeLine P y v))
    (ψ : ∀ v, C.lineObject (C.probeLine P x v) ⟶ 𝟙_ V) : ProbeBoxes P V (CouponColour V) :=
  C.probeBoxes P x y (fun e => (L e).1) (fun e => (L e).2) φ ψ

variable {P} [Finite Vertex] [Finite Edge] {K : Type*} [Field K] [Algebra R K]

/-- The graph with the loop given on an edge agrees with the drawing of that loop in the box of the
band and with the graph with the cut outside. -/
private lemma graphAgreesWith_loop (x y : Edge → C.Colour) (L L' : Edge → Σ W : V, W ⟶ W)
    (φ : ∀ v, 𝟙_ V ⟶ C.lineObject (C.probeLine P y v))
    (ψ : ∀ v, C.lineObject (C.probeLine P x v) ⟶ 𝟙_ V) {e : Edge} {D : Set Edge} (he : e ∉ D)
    (hL : ∀ e' ≠ e, L' e' = L e') (p : Σ W : V, W ⟶ W) (hp : L' e = p) :
    GraphAgreesWith (P.band e ∘ axisAffine bandScale 0)
      (((C.loopBoxes P x y L φ ψ).picture (.cutEdges endPoint (insert e D))).restrict
        (P.band e '' bandBox)ᶜ)
      (((stepPicture (loopStrand (C.obj (x e)) (C.obj (y e)) p.1)
        (loopSquare (C.bandBoxes (x e) (y e) p.2))).map (axisAffine cubeScale 0) :
          SpacePicture V (CouponColour V)).restrict {z | z 1 ∈ Icc (-1 : ℝ) 1})
      ((C.loopBoxes P x y L' φ ψ).graph (.cutEdges endPoint D)) := by
  subst hp
  refine ProbeBoxes.graphAgreesWith_band _ e
    (ProbeBoxes.restrict_picture_compl _ he (mem_insert e D) (fun s => mem_univ _) ⟨rfl, rfl⟩
      ?_ ?_ ?_ ?_) ?_ (coord_one_ne_zero _ _ (fun i => by fin_cases i <;> norm_num [cubeScale]) _ _)
  · rintro (⟨a, l⟩ | ⟨e', k⟩ | ⟨a, k⟩) hi <;>
      simp_all [ProbeStrand.InBand, ProbeMode.HasStrand, ProbeMode.cutEdges]
  · rintro (⟨v, l⟩ | ⟨a, t⟩ | ⟨e', k⟩ | a) hi <;>
      simp_all [ProbeSquare.InBand, ProbeMode.HasSquare, ProbeMode.cutEdges]
  · rintro (⟨a, _ | _⟩ | ⟨e', k⟩ | ⟨a, k⟩) hi -
    · rfl
    · rfl
    · simp only [loopBoxes, probeBoxes, ProbeBoxes.strand, hL e' hi]
    · rfl
  · have key : ∀ (a a' : C.Colour) (k : Fin 7) (p p' : Σ W : V, W ⟶ W), p = p' →
        loopSquare (C.bandBoxes a a' p.2) k = loopSquare (C.bandBoxes a a' p'.2) k := by
      rintro a a' k p p' rfl
      rfl
    rintro (⟨v, _ | _⟩ | ⟨⟨e', s⟩, t⟩ | ⟨e', k⟩ | ⟨e', s⟩) hi -
    · rfl
    · rfl
    · cases s <;> cases t <;> rfl
    · exact key _ _ k _ _ (hL e' hi)
    · cases s <;> rfl
  · rw [ProbeBoxes.restrict_picture_loop _ he]
    exact (map_band_drawing e _ (isDrawing_loop _)).symm

/-- The graph with the cut agrees with the drawing of the cut in the box of the band. -/
private lemma graphAgreesWith_cut (x y : Edge → C.Colour) (L : Edge → Σ W : V, W ⟶ W)
    (φ : ∀ v, 𝟙_ V ⟶ C.lineObject (C.probeLine P y v))
    (ψ : ∀ v, C.lineObject (C.probeLine P x v) ⟶ 𝟙_ V) (e : Edge) (D : Set Edge) :
    GraphAgreesWith (P.band e ∘ axisAffine bandScale 0)
      (((C.loopBoxes P x y L φ ψ).picture (.cutEdges endPoint (insert e D))).restrict
        (P.band e '' bandBox)ᶜ)
      (((stepPicture
        (fun a : Bool × Fin 2 => cutStrand a.1 0 (portLevel a.1) (C.obj (x e)) (C.obj (y e)) a.2)
        (fun s : Bool => endSquare s 0 (portLevel s) (bif s then
          ⟨_, _, C.startPair (x e) (y e)⟩ else ⟨_, _, C.closePair (x e) (y e)⟩))).map
            (axisAffine cubeScale 0) :
          SpacePicture V (CouponColour V)).restrict {z | z 1 ∈ Icc (-1 : ℝ) 1})
      ((C.loopBoxes P x y L φ ψ).graph (.cutEdges endPoint (insert e D))) := by
  refine ProbeBoxes.graphAgreesWith_band _ e rfl ?_
    (coord_one_ne_zero _ _ (fun i => by fin_cases i <;> norm_num [cubeScale]) _ _)
  rw [ProbeBoxes.restrict_picture_cut _ (m := .cutEdges endPoint (insert e D)) (mem_insert e D)
    (fun s => mem_univ _), map_band_drawing e _ (isDrawing_cut _ _)]
  have hQ : (fun s => endSquare s 0 (portLevel s)
      ((C.loopBoxes P x y L φ ψ).portBox (e, s)).bandLabel)
      = fun s : Bool => endSquare s 0 (portLevel s) (bif s then
          ⟨_, _, C.startPair (x e) (y e)⟩ else ⟨_, _, C.closePair (x e) (y e)⟩) :=
    funext fun s => by cases s <;> rfl
  rw [hQ]
  rfl

open Classical in
/-- A combination of loops whose value at the pair of colours of an edge is a multiple of the cut
trades them for the cut there. -/
theorem sum_classOver_eq_smul_band (x y : Edge → C.Colour) (L : Edge → Σ W : V, W ⟶ W)
    (φ : ∀ v, 𝟙_ V ⟶ C.lineObject (C.probeLine P y v))
    (ψ : ∀ v, C.lineObject (C.probeLine P x v) ⟶ 𝟙_ V) {e : Edge} {D : Set Edge} (he : e ∉ D)
    {m : ℕ} {W : Fin m → V} {f : ∀ j, W j ⟶ W j} {w : Fin m → R} {z : R}
    (h : ∑ j, w j • (bandDiagram (C.bandBoxes (x e) (y e) (f j))).eval id (fun _ _ g => g) =
      z • (cutDiagram (C.closePair (x e) (y e)) (C.startPair (x e) (y e))).eval id
        (fun _ _ g => g)) :
    ∑ j, algebraMap R K (w j) • classOver o R K
        ((C.loopBoxes P x y (update L e ⟨W j, f j⟩) φ ψ).graph (.cutEdges endPoint D)) =
      algebraMap R K z • classOver o R K
        ((C.loopBoxes P x y L φ ψ).graph (.cutEdges endPoint (insert e D))) :=
  sum_smul_classOver_eq_smul ((P.isPositiveEmbedding_band e).comp_axisAffine bandScale_pos 0)
    (fun j => ⟨isDrawing_loop (C.bandBoxes (x e) (y e) (f j)),
      C.graphAgreesWith_loop x y L (update L e ⟨W j, f j⟩) φ ψ he
        (fun _ h => update_of_ne h _ _) ⟨W j, f j⟩ (update_self ..)⟩)
    ⟨isDrawing_cut (C.closePair (x e) (y e)) (C.startPair (x e) (y e)),
      C.graphAgreesWith_cut x y L φ ψ e D⟩ h

end SkeinColours

end Canon.Skein

end
