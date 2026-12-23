import Canon.TangleGeneral.DimensionOne.Proofs.Halves.Member
import Canon.TangleGeneral.Slices.Proofs.RegularBase

/-!
# Naturality of the marked curves of a configuration of the halves

The marked curves of a configuration with margins commute with maps of vertices and with selected
intervals: a piece reaches into a smaller box only when its point lies there.

## Main results

* `TangleGeneral.DimensionOne.halfMember_spatial`: maps of vertices.
* `TangleGeneral.DimensionOne.halfMember_reindex`: selected intervals.
-/

open CategoryTheory Set Function HigherBord HigherTangle TangleGeneral.Generation
open TangleGeneral.DimensionZero
open TangleGeneral.Labels (LabelledSimplex points)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.DimensionOne

variable {k l m : ℕ} {K K' : Fin (k + 1) → SimplexCategory}
  {σ : LabelledSimplex (withRadius (halfPlanes k))
    (fun i : Fin (k + 0) ↦ (K i.castSucc).len) l}
  (hm : HasMargins (K := fun i ↦ K i.castSucc) σ.I (toColouredSpread σ))
  (B : C(ExtSimplex l, Turn 0 k))
  (hB : ExtSimplex.IsSmooth fun s ↦ Generation.startVector (B s))
  (J : IntSimplex (K (Fin.last k)).len l)
  (hJ : ∀ (s : ExtSimplex l) j, 0 < J.a j s ∨ J.b j s < 0)
  (sgn : C(ExtSimplex l, Bool))

/-- Equal tangles have equal framings. -/
theorem toFun_congr_tangle {kk : Fin (k + 1) → ℕ} {T T' : TangSimplex 0 k 1 kk l} (h : T = T')
    (t : ExtSimplex l) (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) (hv : v ∈ fibre T.M t)
    (hv' : v ∈ fibre T'.M t) (u : unitInterval) :
    (T.framing t).toFun ⟨v, hv⟩ u = (T'.framing t).toFun ⟨v, hv'⟩ u := by
  subst h
  rfl

section Spatial

variable (f : Fin (m + 1) → Fin (l + 1))

/-- A point of a configuration pulled back. -/
def pointSpatial (p : HalfPoint σ) : HalfPoint (σ.spatial f) :=
  ⟨p.1.spatial f, mem_sections.2 fun s ↦ mem_sections.1 p.2 (ExtSimplex.map f s)⟩

/-- Every point of a pulled back configuration is pulled back. -/
theorem pointSpatial_surjective : Surjective (pointSpatial (σ := σ) f) := fun q ↦ by
  classical
  have h : q.1 ∈ sections ((underTang (K := fun i ↦ K i.castSucc) σ).spatial f) :=
    mem_sections.2 fun s ↦ mem_sections.1 q.2 s
  rw [sections_spatial] at h
  obtain ⟨p, hp, e⟩ := Finset.mem_image.1 h
  exact ⟨⟨p, hp⟩, Subtype.ext e⟩

/-- The label of a pulled back point. -/
theorem sectionColour_spatial (p : HalfPoint σ) (s : ExtSimplex m) :
    sectionColour (K := fun i ↦ K i.castSucc) (σ.spatial f) (pointSpatial f p).1
        (pointSpatial f p).2 s =
      sectionColour (K := fun i ↦ K i.castSucc) σ p.1 p.2 (ExtSimplex.map f s) :=
  rfl

/-- A pulled back point keeps its colour. -/
theorem pointColour_spatial (p : HalfPoint σ) : pointColour (pointSpatial f p) = pointColour p :=
  fst_sectionColour p (ExtSimplex.map f (ExtSimplex.vertex 0))

variable (hm' : HasMargins (K := fun i ↦ K i.castSucc) (σ.spatial f).I
    (toColouredSpread (σ.spatial f)))
  (B' : C(ExtSimplex m, Turn 0 k))
  (hB' : ExtSimplex.IsSmooth fun s ↦ Generation.startVector (B' s))
  (hJ' : ∀ (s : ExtSimplex m) j, 0 < (J.spatial f).a j s ∨ (J.spatial f).b j s < 0)
  (hBf : ∀ s, B' s = B (ExtSimplex.map f s))

include hBf in
/-- Pieces pull back. -/
theorem pointTangle_spatial (p : HalfPoint σ) :
    (pointTangle hm B hB J hJ p).spatial f =
      pointTangle hm' B' hB' (J.spatial f) hJ' (pointSpatial f p) := by
  have hI := (Slices.snocFamily_spatial (K := fun i ↦ (K i).len) σ.I J f).symm
  have hp' := isPlaced_pointPiece hm' B' hB' (J.spatial f) hJ' (pointSpatial f p)
  have hp : (halfPiece B' hB' (pointColour p) (pointCentre (pointSpatial f p))
      (contDiff_pointCentre _) (pointRadius hm' (pointSpatial f p)) (contDiff_pointRadius hm' _)
      (pointRadius_pos hm' _)).IsPlaced
      (halfIntervals (σ := σ.spatial f) (J.spatial f)) := by
    rwa [pointPiece, pointColour_spatial] at hp'
  refine ((halfPiece_tangle_spatial B hB _ _ _ _ f B' hB' _ _ _ hBf (fun s ↦ ?_) (fun s ↦ ?_)
    (isPlaced_pointPiece hm B hB J hJ p) (hI ▸ hp)).trans
      (Curve.tangle_congr_intervals _ hI.symm _ hp)).trans ?_
  · rw [pointCentre_apply, pointCentre_apply]
    rfl
  · rw [pointRadius_apply, pointRadius_apply, sectionColour_spatial]
  · simp only [pointTangle, pointPiece, pointColour_spatial]
    exact Curve.tangle_congr_intervals _ rfl _ _

include hBf in
/-- The curves of a configuration pull back. -/
theorem halfTangle_spatial :
    (halfTangle hm B hB J hJ).spatial f = halfTangle hm' B' hB' (J.spatial f) hJ' := by
  obtain ⟨hI, hM, hF⟩ := isUnion_halfTangle hm B hB J hJ
  refine IsTangUnion.eq ⟨?_, Set.ext fun x ↦ ?_, fun q _ t v hv hv' u ↦ ?_⟩
    (isUnion_halfTangle hm' B' hB' (J.spatial f) hJ')
  · show (fun i ↦ ((halfTangle hm B hB J hJ).I i).spatial f) = _
    rw [hI]
    exact Slices.snocFamily_spatial (K := fun i ↦ (K i).len) σ.I J f
  · simp only [mem_iUnion, Finset.mem_univ, exists_true_left]
    show Total.map f x ∈ (halfTangle hm B hB J hJ).M ↔ _
    rw [mem_halfTangle_iff]
    refine ⟨fun ⟨p, hp⟩ ↦ ⟨pointSpatial f p, ?_⟩, fun ⟨q, hq⟩ ↦ ?_⟩
    · rw [← pointTangle_spatial hm B hB J hJ f hm' B' hB' hJ' hBf p]
      exact hp
    · obtain ⟨p, rfl⟩ := pointSpatial_surjective f q
      rw [← pointTangle_spatial hm B hB J hJ f hm' B' hB' hJ' hBf p] at hq
      exact ⟨p, hq⟩
  · obtain ⟨p, rfl⟩ := pointSpatial_surjective f q
    have e := pointTangle_spatial hm B hB J hJ f hm' B' hB' hJ' hBf p
    have hvp : v ∈ fibre ((pointTangle hm B hB J hJ p).spatial f).M t := e.symm ▸ hv
    refine Eq.trans ?_ (toFun_congr_tangle e t v hvp hv u)
    exact hF p (Finset.mem_univ _) (ExtSimplex.map f t) v hvp hv' u

include hBf in
/-- **The marked curves of a configuration commute with maps of vertices.** -/
theorem halfMember_spatial (sgn' : C(ExtSimplex m, Bool))
    (hsf : ∀ s, sgn' s = sgn (ExtSimplex.map f s)) :
    (halfMember hm B hB J hJ sgn).spatial f =
      halfMember hm' B' hB' (J.spatial f) hJ' sgn' := by
  have e := halfTangle_spatial hm B hB J hJ f hm' B' hB' hJ' hBf
  refine MarkedSimplex.ext_mark e fun q hq hq' ↦ ?_
  obtain ⟨p', hp'⟩ := exists_owner hm' B' hB' (J.spatial f) hJ' ⟨q, hq'⟩
  obtain ⟨p, rfl⟩ := pointSpatial_surjective f p'
  refine ((halfMark_eq hm B hB J hJ sgn (p := p) ⟨(q.1, ExtSimplex.map f q.2), hq⟩ ?_).trans
    ?_).trans (halfMark_eq hm' B' hB' (J.spatial f) hJ' sgn' ⟨q, hq'⟩ hp').symm
  · have h := hp'
    rw [← pointTangle_spatial hm B hB J hJ f hm' B' hB' hJ' hBf p] at h
    exact h
  · rw [pointColour_spatial]
    refine (pieceMark_map B hB (pointColour p) f B' hB' hBf (fun s ↦ ?_) sgn (fun s ↦ ?_) sgn'
      hsf _ _).symm
    · rw [pointCentre_apply, pointCentre_apply]
      rfl
    · rw [pointRadius_apply, pointRadius_apply, sectionColour_spatial]

end Spatial

section Reindex

variable (g : ∀ i : Fin (k + 1), Fin ((K' i).len + 1) →o Fin ((K i).len + 1))

/-- The configuration in selected intervals. -/
abbrev selectedPoints (σ : LabelledSimplex (withRadius (halfPlanes k))
    (fun i : Fin (k + 0) ↦ (K i.castSucc).len) l) :
    LabelledSimplex (withRadius (halfPlanes k)) (fun i : Fin (k + 0) ↦ (K' i.castSucc).len) l :=
  σ.reindex fun i ↦ g i.castSucc

/-- A point in selected intervals is a point. -/
def pointIncl (q : HalfPoint (selectedPoints g σ)) : HalfPoint σ :=
  ⟨q.1, mem_sections.2 fun s ↦ (mem_sections.1 q.2 s).1⟩

include hm in
/-- A place within the radius of a point is on its side of every interval. -/
theorem near_point (p : HalfPoint σ) (s : ExtSimplex l) (i : Fin k) {y : ℝ}
    (hy : |y - p.1.toFun s i| ≤ (sectionColour (K := fun i ↦ K i.castSucc) σ p.1 p.2 s).2)
    (j : Fin ((K i.castSucc).len + 1)) :
    (p.1.toFun s i < (σ.I i).a j s ∧ y < (σ.I i).a j s) ∨
      ((σ.I i).b j s < p.1.toFun s i ∧ (σ.I i).b j s < y) := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hy
  obtain ⟨ha, hb⟩ : (sectionColour (K := fun i ↦ K i.castSucc) σ p.1 p.2 s).2 <
        |p.1.toFun s i - (σ.I i).a j s| ∧
      (sectionColour (K := fun i ↦ K i.castSucc) σ p.1 p.2 s).2 <
        |p.1.toFun s i - (σ.I i).b j s| := hm.lt_wall _ (mk_mem_toColouredSpread p) s i j
  rcases (DimensionZero.lt_or_lt p.2 i j s :
      p.1.toFun s i < (σ.I i).a j s ∨ (σ.I i).b j s < p.1.toFun s i) with h | h
  · have h' : p.1.toFun s i - (σ.I i).a j s < 0 := sub_neg.2 h
    rw [abs_of_neg h'] at ha
    exact Or.inl ⟨h, by linarith⟩
  · have h' : 0 < p.1.toFun s i - (σ.I i).b j s := sub_pos.2 h
    rw [abs_of_pos h'] at hb
    exact Or.inr ⟨h, by linarith⟩

include hm in
/-- A point near which a place is in the selected intervals is there itself. -/
theorem exists_pointIncl_of_near {p : HalfPoint σ} (s : ExtSimplex l) (y : Fin k → ℝ)
    (hy : ∀ i, |y i - p.1.toFun s i| ≤
      (sectionColour (K := fun i ↦ K i.castSucc) σ p.1 p.2 s).2)
    (hbox : ∀ i : Fin k, (σ.I i).a (g i.castSucc 0) s < y i ∧
      y i < (σ.I i).b (g i.castSucc (Fin.last _)) s) :
    ∃ q, pointIncl g q = p := by
  have key : ∀ (t : ExtSimplex l) (i : Fin k), (σ.I i).a (g i.castSucc 0) t < p.1.toFun t i ∧
      p.1.toFun t i < (σ.I i).b (g i.castSucc (Fin.last _)) t := by
    intro t i
    obtain ⟨h₁, h₂⟩ := hbox i
    constructor
    · have h : (σ.I i).b (g i.castSucc 0) s < p.1.toFun s i :=
        ((near_point hm p s i (hy i) _).resolve_left fun h ↦ by linarith [h.2]).1
      exact ((σ.I i).lt _ t).trans ((b_lt_iff p.2 i _ s t).1 h)
    · have h : ¬ (σ.I i).b (g i.castSucc (Fin.last _)) s < p.1.toFun s i := fun h ↦ by
        rcases near_point hm p s i (hy i) (g i.castSucc (Fin.last _)) with h' | h'
        · linarith [h'.1, (σ.I i).lt (g i.castSucc (Fin.last _)) s]
        · linarith [h'.2]
      exact ((DimensionZero.lt_or_lt p.2 i _ t).resolve_right
        fun h' ↦ h ((b_lt_iff p.2 i _ s t).2 h')).trans ((σ.I i).lt _ t)
  exact ⟨⟨p.1, mem_sections.2 fun t ↦ ⟨mem_sections.1 p.2 t, fun i ↦ key t i⟩⟩, Subtype.ext rfl⟩

include hm hJ in
/-- A piece reaches into selected intervals only when its point lies there. -/
theorem exists_pointIncl {p : HalfPoint σ} {x : Total 0 (k + 1) l}
    (hx : x ∈ (pointTangle hm B hB J hJ p).M)
    (hbox : x.2 ∈ boxFamily fun i ↦ (halfIntervals (σ := σ) J i).reindex (g i)) :
    ∃ q, pointIncl g q = p := by
  refine exists_pointIncl_of_near hm g x.2.2 (fun i ↦ x.2.1 i.castSucc) (fun i ↦ ?_) fun i ↦ ?_
  · rw [← pointCentre_apply, ← pointRadius_apply hm,
      show x.2.1 i.castSucc = (pointPiece hm B hB p).path
        ((pointPiece hm B hB p).coord (x.2.1, x.2.2.1), x.2.2.1) i.castSucc from congrFun hx.2 _]
    exact abs_halfPiece_sub_le B hB (pointColour p) (contDiff_pointCentre p)
      (contDiff_pointRadius hm p) (pointRadius_pos hm p) _ x.2.2 i
  · have := hbox i.castSucc
    simp only [halfIntervals, IntSimplex.snocFamily_castSucc] at this
    exact this

variable (hm' : HasMargins (K := fun i ↦ K' i.castSucc) (selectedPoints g σ).I
    (toColouredSpread (selectedPoints g σ)))
  (hJ' : ∀ (s : ExtSimplex l) j, 0 < (J.reindex (g (Fin.last k))).a j s ∨
    (J.reindex (g (Fin.last k))).b j s < 0)

/-- The selected intervals of a union. -/
theorem halfIntervals_reindex :
    (fun i ↦ (halfIntervals (σ := σ) J i).reindex (g i)) =
      halfIntervals (σ := selectedPoints g σ) (J.reindex (g (Fin.last k))) := by
  funext i
  induction i using Fin.lastCases with
  | last => simp [halfIntervals]
  | cast i => simp [halfIntervals, selectedPoints, LabelledSimplex.reindex, PBordSimplex.reindex]

/-- Pieces in selected intervals. -/
theorem pointTangle_reindex (q : HalfPoint (selectedPoints g σ)) :
    (pointTangle hm B hB J hJ (pointIncl g q)).reindex g =
      pointTangle hm' B hB (J.reindex (g (Fin.last k))) hJ' q :=
  (Generation.Curve.tangle_reindex _ _ g).trans
    (Curve.tangle_congr_intervals _ (halfIntervals_reindex (σ := σ) J g) _
      (isPlaced_pointPiece hm' B hB _ hJ' q))

/-- The curves of a configuration in selected intervals. -/
theorem halfTangle_reindex :
    (halfTangle hm B hB J hJ).reindex g =
      halfTangle hm' B hB (J.reindex (g (Fin.last k))) hJ' := by
  obtain ⟨hI, hM, hF⟩ := isUnion_halfTangle hm B hB J hJ
  refine IsTangUnion.eq ⟨?_, Set.ext fun x ↦ ?_, fun q _ t v hv hv' u ↦ ?_⟩
    (isUnion_halfTangle hm' B hB (J.reindex (g (Fin.last k))) hJ')
  · show (fun i ↦ ((halfTangle hm B hB J hJ).I i).reindex (g i)) = _
    rw [hI]
    exact halfIntervals_reindex J g
  · simp only [mem_iUnion, Finset.mem_univ, exists_true_left]
    refine ⟨fun hx ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
    · obtain ⟨hx₁, hx₂⟩ : x ∈ (halfTangle hm B hB J hJ).M ∧
        x.2 ∈ boxFamily fun i ↦ ((halfTangle hm B hB J hJ).I i).reindex (g i) := hx
      rw [hI] at hx₂
      obtain ⟨p, hp⟩ := (mem_halfTangle_iff hm B hB J hJ).1 hx₁
      obtain ⟨q, rfl⟩ := exists_pointIncl hm B hB J hJ g hp hx₂
      exact ⟨q, pointTangle_reindex hm B hB J hJ g hm' hJ' q ▸ (⟨hp, hx₂⟩ :
        x ∈ ((pointTangle hm B hB J hJ (pointIncl g q)).reindex g).M)⟩
    · rw [← pointTangle_reindex hm B hB J hJ g hm' hJ' q] at hq
      refine ⟨(mem_halfTangle_iff hm B hB J hJ).2 ⟨_, hq.1⟩, ?_⟩
      rw [hI]
      exact hq.2
  · have e := pointTangle_reindex hm B hB J hJ g hm' hJ' q
    have hvp : v ∈ fibre ((pointTangle hm B hB J hJ (pointIncl g q)).reindex g).M t :=
      e.symm ▸ hv
    refine Eq.trans ?_ (toFun_congr_tangle e t v hvp hv u)
    exact hF _ (Finset.mem_univ _) t v hvp.1 hv'.1 u

/-- **The marked curves of a configuration commute with selected intervals.** -/
theorem halfMember_reindex :
    (halfMember hm B hB J hJ sgn).reindex g =
      halfMember hm' B hB (J.reindex (g (Fin.last k))) hJ' sgn := by
  refine MarkedSimplex.ext_mark (halfTangle_reindex hm B hB J hJ g hm' hJ') fun q hq hq' ↦ ?_
  obtain ⟨p, hp⟩ := exists_owner hm' B hB (J.reindex (g (Fin.last k))) hJ' ⟨q, hq'⟩
  refine (halfMark_eq hm B hB J hJ sgn (p := pointIncl g p) ⟨q, hq.1⟩ ?_).trans
    (halfMark_eq hm' B hB (J.reindex (g (Fin.last k))) hJ' sgn ⟨q, hq'⟩ hp).symm
  exact ((pointTangle_reindex hm B hB J hJ g hm' hJ' p).symm ▸ hp :
    boxPoint ⟨q, hq'⟩ ∈ ((pointTangle hm B hB J hJ (pointIncl g p)).reindex g).M).1

end Reindex

end TangleGeneral.DimensionOne
