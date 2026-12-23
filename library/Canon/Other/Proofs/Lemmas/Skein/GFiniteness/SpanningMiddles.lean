import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.DrawingTurn
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.SpanningBranches
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.SpanningMaster
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.SpanningPlug
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.CollaredPicture
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.Glue

/-!
# Replacing the middles

Across each edge a graph in normal form shows a drawing without coupons. Its value is a
combination of turns through colours, each followed by a coupon on either side, so the class of the
graph is spanned by graphs that show such a branching layout across every edge.

## Main statements

* `Canon.RibbonSkeinModule.exists_branch_relation`: the step at one cube.
* `Canon.Skein.GraphModel.SpanningFrame.classIn_mem_span_midHybrid`: all middles.
-/

noncomputable section

open Set Function TensorProduct
open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory

namespace Canon

universe u v w wM

open Skein
open Skein.RibbonExamples (Space)
open Skein.RibbonTangle (IsCollared IsBoxed)

namespace Skein

section Slabs

/-- A higher bottom slab is larger. -/
lemma bottomSlab_mono {ε ε' : ℝ} (h : ε ≤ ε') : bottomSlab ε ⊆ bottomSlab ε' :=
  fun _ hz => ⟨hz.1, hz.2.trans (by linarith)⟩

/-- A higher top slab is larger. -/
lemma topSlab_mono {ε ε' : ℝ} (h : ε ≤ ε') : topSlab ε ⊆ topSlab ε' :=
  fun _ hz => ⟨hz.1, le_trans (by linarith) hz.2⟩

/-- A closed cube turned is the closed cube. -/
lemma image_halfTurnCube_closedBox : halfTurnCube '' closedBox = closedBox := by
  rw [image_eq_preimage_of_inverse halfTurnCube_halfTurnCube halfTurnCube_halfTurnCube]
  ext z
  simp [closedBox, abs_halfTurnCube]

/-- The bottom slab turned is the top slab. -/
lemma image_halfTurnCube_bottomSlab (ε : ℝ) : halfTurnCube '' bottomSlab ε = topSlab ε := by
  rw [image_eq_preimage_of_inverse halfTurnCube_halfTurnCube halfTurnCube_halfTurnCube]
  exact halfTurnCube_preimage_bottomSlab ε

/-- The part of a branching layout in the closed cube lies in it. -/
lemma BranchShape.points_restrict_closedBox {κ : Type u}
    {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} {x y : TangleEnd κ}
    {l r : List (TangleEnd κ)} (L : BranchShape l.length r.length) {ν : ℝ} (hν : 0 < ν)
    (e : Coupon [] [x, y]) (f : Coupon [x] l) (g : Coupon [y] r) :
    ((stepPicture (L.strand hν x y) (L.square e f g)).restrict closedBox).points ⊆ closedBox := by
  rintro z (⟨d, hd, rfl⟩ | hz)
  · exact hd.2
  · obtain ⟨_, ⟨⟨j, rfl⟩, -⟩, p, rfl⟩ := mem_iUnion₂.1 hz
    obtain ⟨h0, h1, h1', h2⟩ := L.square_mem e f g j p
    intro k
    fin_cases k
    · exact h0.le
    · exact abs_le.2 ⟨h1.le, h1'.le.trans L.rampEnd_le⟩
    · simp [h2]

end Slabs

end Skein

namespace RibbonSkeinModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type wM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {o : ManifoldOrientation I M} {R : Type w} [CommRing R] [IsDomain R]
  {K : Type*} [Field K] [Algebra R K]
  {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  [BraidedCategory V] [RibbonCategory V] [Preadditive V] [Linear R V] [MonoidalPreadditive V]
  [MonoidalLinear R V]

/-- **The step at one cube.** A graph that shows, in a cube inside the piece, a drawing without
coupons between rows on the top face has, up to a scalar, the class of a combination of graphs
that show branching layouts there. -/
theorem exists_branch_relation (C : SkeinColours V R) (hinj : Injective (algebraMap R K))
    (U : TopologicalSpace.Opens M) {φ : Space → M} (hφ : IsPositiveEmbedding o φ)
    (hφU : ∀ z, φ z ∈ U) {T : ClosedEmbeddedRibbonGraph V (CouponColour V) I M}
    (hTU : T.1.image ⊆ U) {δ : ℝ} (hT : IsCollared (φ ∘ halfTurnCube) T δ)
    (hQ : ((RibbonPicture.ofGraph T.1).restrict (φ '' closedBox)).coupons = ∅)
    {l r : List (TangleEnd V)} (L : BranchShape l.length r.length) {b : Bool}
    (hb : L.bottom (!b) + L.height (!b) < L.bottom b) (hramp : L.rampEnd < 1) {ν : ℝ} (hν : 0 < ν)
    {ε : ℝ} (hε : 0 < ε) (hrow : (RibbonPicture.ofGraph T.1).restrict (φ '' topSlab ε) =
      ((rowPicture (l ++ r) hν L.topPlace : SpacePicture V (CouponColour V)).restrict
        (topSlab ε)).map φ) :
    classIn o R K U T hTU ∈ Submodule.span K
      {x | ∃ (T' : ClosedEmbeddedRibbonGraph V (CouponColour V) I M) (hT' : T'.1.image ⊆ U)
        (a : C.Colour) (f : CouponColour V [(C.obj a, true)] l)
        (g : CouponColour V [(C.obj a, false)] r),
        a ∈ C.colours (C.lvl (endsObject id l)) ∧
        Disjoint ((RibbonPicture.ofGraph T.1).restrict (φ '' closedBox)ᶜ).points
          (φ '' closedBox) ∧
        RibbonPicture.ofGraph T'.1 =
          ((RibbonPicture.ofGraph T.1).restrict (φ '' closedBox)ᶜ).union
            (((stepPicture (L.strand hν (C.obj a, true) (C.obj a, false))
              (L.square (C.bendUp a) f g)).restrict closedBox).map φ) ∧
        x = classIn o R K U T' hT'} := by
  set ψ : Space → M := φ ∘ halfTurnCube with hψdef
  have hψ : IsPositiveEmbedding o ψ := hφ.comp_halfTurnCube
  have hψbox : ψ '' closedBox = φ '' closedBox := by
    rw [hψdef, image_comp, image_halfTurnCube_closedBox]
  have hψslab : ∀ η, ψ '' bottomSlab η = φ '' topSlab η := fun η => by
    rw [hψdef, image_comp, image_halfTurnCube_bottomSlab]
  have hd : MDifferentiable (𝓡 3) (𝓡 3) halfTurnCube :=
    contDiff_halfTurnCube.contMDiff.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hmap : ∀ P : SpacePicture V (CouponColour V),
      ((P.map halfTurnCube : SpacePicture V (CouponColour V)).map φ :
        RibbonPicture V (CouponColour V) I M) = P.map ψ := fun P =>
    RibbonPicture.map_map P hd (hφ.2.1.mdifferentiable (by simp))
  have hback : ∀ P : SpacePicture V (CouponColour V),
      ((P.map φ : RibbonPicture V (CouponColour V) I M)) =
        (P.map halfTurnCube : SpacePicture V (CouponColour V)).map ψ := fun P => by
    rw [RibbonPicture.map_map P hd (hψ.2.1.mdifferentiable (by simp)), hψdef]
    congr 1
    funext z
    simp [halfTurnCube_halfTurnCube]
  -- a drawing in the piece
  obtain ⟨G, δ', s, d, T₁, hT₁, η, hη, -, hdraw, -, htr, hdis, heq, hclass, hbot, hnoQ⟩ :=
    hT.exists_drawing_of_subset (o := o) (R := R) (K := K) hψ (fun z => hφU _) hTU
  have hGQ : (RibbonPicture.ofGraph G).coupons = ∅ := hnoQ (hψbox ▸ hQ)
  -- its ends
  have hn : (turnEnds (l ++ r)).length = (l ++ r).length := by simp [turnEnds, add_comm]
  set x' : Fin (turnEnds (l ++ r)).length → ℝ := fun i => -L.topPlace (Fin.rev (Fin.cast hn i))
  have hrowturn := map_halfTurnCube_rowPicture (Coupon := CouponColour V) (l ++ r) hν L.topPlace
    (x' := x') fun i => rfl
  have hs : s = turnEnds (l ++ r) := by
    refine Skein.RibbonTangle.bottom_eq_of_rowPicture hdraw (lt_min hε hη) hν (x := x')
      (fun i j hij => ?_) (fun i => ?_) ?_
    · exact neg_lt_neg (L.topPlace_strictMono (Fin.rev_lt_rev.2 hij))
    · obtain ⟨h1, h2⟩ := L.topPlace_mem (Fin.rev (Fin.cast hn i))
      exact ⟨neg_lt_neg h2, by simp only [x']; linarith⟩
    · have h1 := congrArg (RibbonPicture.restrict · (ψ '' bottomSlab (min ε η))) hbot
      have h2 := congrArg (RibbonPicture.restrict · (φ '' topSlab (min ε η))) hrow
      rw [RibbonPicture.restrict_restrict _ (image_mono (bottomSlab_mono (min_le_right _ _))),
        RibbonPicture.restrict_map, hψ.1.injective.preimage_image,
        RibbonPicture.restrict_restrict _ (bottomSlab_mono (min_le_right _ _)), hψslab] at h1
      rw [RibbonPicture.restrict_restrict _ (image_mono (topSlab_mono (min_le_left _ _))),
        RibbonPicture.restrict_map, hφ.1.injective.preimage_image,
        RibbonPicture.restrict_restrict _ (topSlab_mono (min_le_left _ _)), h1, hback] at h2
      have h3 := congrArg (RibbonPicture.preimage (I := 𝓡 3) ψ) h2
      rw [RibbonPicture.preimage_map hψ.1.injective fun p => (hψ.bijective_mfderiv p).1,
        RibbonPicture.preimage_map hψ.1.injective fun p => (hψ.bijective_mfderiv p).1,
        ← halfTurnCube_preimage_bottomSlab, ← RibbonPicture.restrict_map, hrowturn] at h3
      exact h3
  subst hs
  -- the turned drawing and its value
  obtain ⟨d₀, hd₀⟩ := hdraw.exists_map_halfTurnCube hGQ
  set d' : SlicedTangle V (CouponColour V) [] (l ++ r) := d₀.copy rfl (turnEnds_turnEnds _)
  have hd' : IsDrawing (RibbonPicture.map halfTurnCube (RibbonPicture.ofGraph G)) d' := hd₀
  obtain ⟨c, m, a, f, g, hc, ha, hsum⟩ :=
    C.exists_middle_relation l r (d'.eval id fun _ _ k => k)
  -- the graphs
  set η' := min (min ε η) (1 - L.rampEnd)
  have hη' : 0 < η' := lt_min (lt_min hε hη) (by linarith)
  let P : ∀ k, SpacePicture V (CouponColour V) := fun k =>
    (stepPicture (L.strand hν (C.obj (a k), true) (C.obj (a k), false))
      (L.square (C.bendUp (a k)) (f k) (g k))).restrict closedBox
  have hgraph : ∀ k, ∃ T' : ClosedEmbeddedRibbonGraph V (CouponColour V) I M,
      Disjoint ((RibbonPicture.ofGraph T.1).restrict (φ '' closedBox)ᶜ).points (φ '' closedBox) ∧
      RibbonPicture.ofGraph T'.1 =
        ((RibbonPicture.ofGraph T.1).restrict (φ '' closedBox)ᶜ).union ((P k).map φ) := by
    intro k
    obtain ⟨S, -, hS, δ₁, hScol⟩ := L.exists_plugged (x := (C.obj (a k), true))
      (y := (C.obj (a k), false)) (C.bendUp (a k)) (f k) (g k) hφ hramp
      (fun z => (0 : endsObject id [z] ⟶ endsObject id [])) hν
    have hrows : (RibbonPicture.ofGraph T.1).restrict (ψ '' bottomSlab η') =
        (RibbonPicture.ofGraph S.1).restrict (ψ '' bottomSlab η') := by
      have h1 := congrArg (RibbonPicture.restrict · (φ '' topSlab η')) hrow
      have h2 := congrArg (RibbonPicture.restrict · (φ '' topSlab η')) hS
      have hle : η' ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
      have hsub : topSlab η' ⊆ closedBox := fun _ hz => hz.1
      rw [RibbonPicture.restrict_restrict _ (image_mono (topSlab_mono hle)),
        RibbonPicture.restrict_map, hφ.1.injective.preimage_image,
        RibbonPicture.restrict_restrict _ (topSlab_mono hle)] at h1
      rw [RibbonPicture.restrict_restrict _ (image_mono hsub), RibbonPicture.restrict_map,
        hφ.1.injective.preimage_image, RibbonPicture.restrict_restrict _ hsub,
        L.restrict_topSlab hν _ _ _ (by linarith [min_le_right (min ε η) (1 - L.rampEnd)])] at h2
      rw [hψslab, h1, h2]
    obtain ⟨T', h1, h2⟩ := RibbonTangle.exists_glue hψ hT hScol hη' hrows
    rw [hψbox, hS] at h2
    rw [hψbox] at h1
    exact ⟨T', h1, h2⟩
  choose T' hdis' heq' using hgraph
  have hU' : ∀ k, (T' k).1.image ⊆ U := fun k => by
    rw [← RibbonPicture.points_ofGraph, heq', RibbonPicture.points_union, RibbonPicture.points_map]
    refine union_subset ?_ ?_
    · refine (RibbonPicture.points_restrict_subset _ _).trans ?_
      rwa [RibbonPicture.points_ofGraph]
    · rintro _ ⟨z, -, rfl⟩
      exact hφU z
  -- the relation
  have hfirst : IsDrawing (RibbonPicture.map halfTurnCube (RibbonPicture.ofGraph G)) d' ∧
      GraphAgreesWith φ ((RibbonPicture.ofGraph T.1).restrict (φ '' closedBox)ᶜ)
        (RibbonPicture.map halfTurnCube (RibbonPicture.ofGraph G)) T₁ := by
    rw [hψbox] at hdis heq
    refine ⟨hd', hdis, by rw [hmap, heq], ?_⟩
    rintro _ ⟨p, hp, rfl⟩ hy
    show coord 1 (tangentMap (𝓡 3) (𝓡 3) halfTurnCube p.direction) ≠ 0
    rw [coord_tangentMap_halfTurnCube]
    have hy' : |halfTurnCube p.framed.proj 1| = 1 := hy
    rw [abs_halfTurnCube] at hy'
    simpa using htr p hp hy'
  have hrest : ∀ k, IsDrawing (P k) (branchDiagram (C.bendUp (a k)) (f k) (g k) b) ∧
      GraphAgreesWith φ ((RibbonPicture.ofGraph T.1).restrict (φ '' closedBox)ᶜ) (P k) (T' k) := by
    intro k
    have hslab := L.isDrawing_branchDiagram hν (C.bendUp (a k)) (f k) (g k) b hb
    set Q := stepPicture (L.strand hν (C.obj (a k), true) (C.obj (a k), false))
      (L.square (C.bendUp (a k)) (f k) (g k))
    have heqP : P k = Q.restrict {z | z 1 ∈ Icc (-1 : ℝ) 1} := by
      refine RibbonPicture.restrict_congr _ fun z hz => ⟨fun h => abs_le.1 (h 1), fun h => ?_⟩
      have hz' : z ∈ (Q.restrict {z | z 1 ∈ Icc (-1 : ℝ) 1}).points := by
        rcases hz with ⟨p, hp, rfl⟩ | hz
        · exact .inl ⟨p, ⟨hp, h⟩, rfl⟩
        · obtain ⟨q, hq, p, rfl⟩ := mem_iUnion₂.1 hz
          exact .inr (mem_iUnion₂.2 ⟨q, ⟨hq, p, h⟩, p, rfl⟩)
      obtain ⟨h0, h1, h2⟩ := hslab.1 z hz'
      intro j
      fin_cases j
      exacts [h0.le, h1, h2.le]
    refine ⟨heqP ▸ hslab, hdis' k, heq' k, ?_⟩
    rintro p ⟨hp, -⟩ hy
    obtain ⟨i, t, ht, q, hq, rfl⟩ := (mem_ribbons_stepPicture _ _).1 hp
    set S₀ := L.strand hν (C.obj (a k), true) (C.obj (a k), false) i
    have hr' := S₀.rate_pos
    show (q • S₀.rate • S₀.slope (S₀.height t) : Space) 1 ≠ 0
    cases hu : S₀.up <;> rw [hu] at hr' <;> simp [StepStrand.slope] at hr' ⊢ <;>
      exact ⟨hq.ne', by linarith⟩
  have hval : ∑ i, (Fin.cons c fun _ => (-1 : R) : Fin (m + 1) → R) i •
      ((Fin.cons d' fun k => branchDiagram (C.bendUp (a k)) (f k) (g k) b :
        Fin (m + 1) → SlicedTangle V (CouponColour V) [] (l ++ r)) i).eval id
          (fun _ _ k => k) = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, neg_smul, one_smul, Finset.sum_neg_distrib,
      ← sub_eq_add_neg, sub_eq_zero]
    exact hsum fun _ => b
  have hrel := sum_smul_classIn_eq_zero (o := o) (R := R) (K := K) (U := U) hφ hφU
    (K₀ := (RibbonPicture.ofGraph T.1).restrict (φ '' closedBox)ᶜ)
    (d := Fin.cons d' fun k => branchDiagram (C.bendUp (a k)) (f k) (g k) b)
    (P := Fin.cons (RibbonPicture.map halfTurnCube (RibbonPicture.ofGraph G)) P)
    (T := Fin.cons T₁ T') (c := Fin.cons c fun _ => (-1 : R))
    (Fin.cases hT₁ hU') (Fin.cases hfirst hrest) hval
  rw [Fin.sum_univ_succ] at hrel
  simp only [Fin.cons_zero, Fin.cons_succ, map_neg, map_one] at hrel
  have hrel' : algebraMap R K c • classIn o R K U T₁ hT₁ =
      ∑ k, classIn o R K U (T' k) (hU' k) := by
    rw [← sub_eq_zero, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    refine Eq.trans ?_ hrel
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun k _ => (neg_one_smul K _).symm)
  have hc' : algebraMap R K c ≠ 0 := fun h => hc (hinj (h.trans (map_zero _).symm))
  rw [hclass, ← inv_smul_smul₀ hc' (classIn o R K U T₁ hT₁), hrel']
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ => Submodule.subset_span ?_)
  exact ⟨T' k, hU' k, a k, f k, g k, ha k, hdis' k, heq' k, rfl⟩

end RibbonSkeinModule

namespace Skein.GraphModel.SpanningFrame

open RibbonSkeinModule

variable {M : Type wM} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : ManifoldOrientation (𝓡 3) M} {Γ : GraphModel o}
  (F : Γ.SpanningFrame) {R : Type w} [CommRing R] [IsDomain R]
  {K : Type*} [Field K] [Algebra R K]
  {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  [BraidedCategory V] [RibbonCategory V] [Preadditive V] [Linear R V] [MonoidalPreadditive V]
  [MonoidalLinear R V]

/-- **All middles.** A graph in the piece that is collared in the cube across every edge, has no
coupon there and shows rows near the exits on the top face has the class of a combination of
graphs in which every middle is replaced. -/
theorem classIn_mem_span_midHybrid (C : SkeinColours V R) (hinj : Injective (algebraMap R K))
    {T : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M}
    (hT : T.1.image ⊆ Γ.regionOpens) (n : Γ.Edge → ℕ) {N N₀ : ℕ}
    (hlvl : ∀ i, C.lvl (T.1.strandColour i) ≤ N₀) (hn : ∀ e, n e * N₀ ≤ N)
    (hcol : ∀ e, ∃ δ, IsCollared (F.mid e ∘ halfTurnCube) T δ)
    (hQ : ∀ e, ((RibbonPicture.ofGraph T.1).restrict (F.mid e '' closedBox)).coupons = ∅)
    (hrows : ∀ e, ∃ (l r : List (TangleEnd V)) (pl : Fin l.length → ℝ) (pr : Fin r.length → ℝ)
      (hl : StrictMono pl) (hr : StrictMono pr) (hl' : ∀ i, |pl i - F.top (e, true)| < F.size)
      (hr' : ∀ i, |pr i - F.top (e, false)| < F.size),
      l.length = n e ∧ (∀ x ∈ l, ∃ i, x.1 = T.1.strandColour i) ∧
      ∃ ε > 0, (RibbonPicture.ofGraph T.1).restrict (F.mid e '' topSlab ε) =
        ((rowPicture (l ++ r) F.unit_pos (F.midShape e pl pr hl hr hl' hr').topPlace :
          SpacePicture V (CouponColour V)).restrict (topSlab ε)).map (F.mid e)) :
    classIn o R K Γ.regionOpens T hT ∈ Submodule.span K
      {x | ∃ (H : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M)
        (h : F.IsMidHybrid C T Finset.univ N H),
        x = classIn o R K Γ.regionOpens H h.image_subset} := by
  classical
  suffices key : ∀ done : Finset Γ.Edge, classIn o R K Γ.regionOpens T hT ∈ Submodule.span K
      {x | ∃ (H : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M)
        (h : F.IsMidHybrid C T done N H),
        x = classIn o R K Γ.regionOpens H h.image_subset} from key Finset.univ
  intro done
  induction done using Finset.induction_on with
  | empty =>
    exact Submodule.subset_span ⟨T, ⟨hT, rfl, fun e he => absurd he (Finset.notMem_empty e)⟩, rfl⟩
  | insert e done he ih =>
    refine Submodule.span_le.2 ?_ ih
    rintro x ⟨H, hH, rfl⟩
    set W : Set M := ⋃ e' ∈ done, F.mid e' '' closedBox
    set B : Set M := F.mid e '' closedBox
    have hBW : B ⊆ Wᶜ := by
      rintro _ ⟨z, -, rfl⟩ hm
      obtain ⟨e', he', z', -, hz'⟩ := mem_iUnion₂.1 hm
      exact F.mid_ne_mid (fun h => he (by rwa [← h])) z' z hz'
    have hsame : ∀ U ⊆ Wᶜ, (RibbonPicture.ofGraph H.1).restrict U =
        (RibbonPicture.ofGraph T.1).restrict U := fun U hU => by
      rw [← RibbonPicture.restrict_restrict _ hU, hH.restrict_compl,
        RibbonPicture.restrict_restrict _ hU]
    obtain ⟨δ, hδ⟩ := hcol e
    obtain ⟨l, r, pl, pr, hl, hr, hl', hr', hlen, hcl, ε, hε, hrow⟩ := hrows e
    set L := F.midShape e pl pr hl hr hl' hr'
    have hbox : (F.mid e ∘ halfTurnCube) '' closedBox = B := by
      rw [image_comp, image_halfTurnCube_closedBox]
    have hHcol : IsCollared (F.mid e ∘ halfTurnCube) H δ :=
      hδ.of_restrict_eq (by rw [hbox]; exact hsame _ hBW)
    have hramp : L.rampEnd < 1 := by
      show 1 - F.layer / 4 < 1
      linarith [F.layer_pos]
    have hmem := exists_branch_relation (K := K) C hinj Γ.regionOpens
      (F.isPositiveEmbedding_mid e) (F.mid_mem_region e) hH.image_subset hHcol
      (by rw [hsame _ hBW]; exact hQ e) L (F.midOrder_spec e pl pr hl hr hl' hr') hramp F.unit_pos
      hε (by rw [hsame _ ((image_mono fun _ hz => hz.1).trans hBW)]; exact hrow)
    refine Submodule.span_mono ?_ hmem
    rintro x ⟨H', hH'U, a, f, g, ha, hdis, heq, rfl⟩
    have hlevel : C.lvl (endsObject id l) ≤ N := by
      refine (C.lvl_endsObject l).trans ((List.sum_le_card_nsmul _ N₀ ?_).trans ?_)
      · intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        obtain ⟨i, hi⟩ := hcl y hy
        rw [hi]
        exact hlvl i
      · simpa [hlen] using hn e
    refine ⟨H', ⟨hH'U, ?_, fun e' he' => ?_⟩, rfl⟩
    · have hWsub : (⋃ e' ∈ insert e done, F.mid e' '' closedBox)ᶜ ⊆ Wᶜ ∩ Bᶜ := by
        rw [Finset.set_biUnion_insert, compl_union]
        exact fun z hz => ⟨hz.2, hz.1⟩
      have hoff : Disjoint
          (((stepPicture (L.strand F.unit_pos (C.obj a, true) (C.obj a, false))
            (L.square (C.bendUp a) f g)).restrict closedBox).map (F.mid e) :
              RibbonPicture V (CouponColour V) (𝓡 3) M).points
          (⋃ e' ∈ insert e done, F.mid e' '' closedBox)ᶜ := by
        rw [RibbonPicture.points_map]
        refine disjoint_left.2 ?_
        rintro _ ⟨z, hz, rfl⟩ hz'
        exact (hWsub hz').2 ⟨z, L.points_restrict_closedBox F.unit_pos _ _ _ hz, rfl⟩
      rw [heq, RibbonPicture.restrict_union, RibbonPicture.restrict_eq_empty hoff,
        (RibbonPicture.union_empty _).1, RibbonPicture.restrict_restrict _ fun z hz => (hWsub hz).2]
      exact hsame _ fun z hz => (hWsub hz).1
    · rcases Finset.mem_insert.1 he' with rfl | he'
      · refine ⟨a, C.colours_mono hlevel ha, l, r, pl, pr, hl, hr, hl', hr', f, g, ?_⟩
        rw [heq, RibbonPicture.restrict_union, RibbonPicture.restrict_eq_empty hdis,
          (RibbonPicture.union_empty _).2, RibbonPicture.restrict_eq_self]
        rw [RibbonPicture.points_map]
        exact image_mono fun z hz => L.points_restrict_closedBox F.unit_pos _ _ _ hz
      · have hne : e' ≠ e := fun h => he (h ▸ he')
        have hsub : F.mid e' '' closedBox ⊆ Bᶜ := by
          rintro _ ⟨z, -, rfl⟩ ⟨z', -, hz'⟩
          exact F.mid_ne_mid hne z z' hz'.symm
        obtain ⟨a', ha', l', r', pl', pr', hl₁, hr₁, hl₂, hr₂, f', g', h'⟩ :=
          hH.restrict_mid e' he'
        refine ⟨a', ha', l', r', pl', pr', hl₁, hr₁, hl₂, hr₂, f', g', ?_⟩
        have hoff : Disjoint
            (((stepPicture (L.strand F.unit_pos (C.obj a, true) (C.obj a, false))
              (L.square (C.bendUp a) f g)).restrict closedBox).map (F.mid e) :
                RibbonPicture V (CouponColour V) (𝓡 3) M).points
            (F.mid e' '' closedBox) := by
          rw [RibbonPicture.points_map]
          refine disjoint_left.2 ?_
          rintro _ ⟨z, hz, rfl⟩ hz'
          exact hsub hz' ⟨z, L.points_restrict_closedBox F.unit_pos _ _ _ hz, rfl⟩
        rw [heq, RibbonPicture.restrict_union, RibbonPicture.restrict_eq_empty hoff,
          (RibbonPicture.union_empty _).1, RibbonPicture.restrict_restrict _ hsub, h']

end Skein.GraphModel.SpanningFrame

end Canon
