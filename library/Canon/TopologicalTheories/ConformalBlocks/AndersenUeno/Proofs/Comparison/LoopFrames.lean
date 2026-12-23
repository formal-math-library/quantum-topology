/-
A pair of points pushed round a curve of a torus.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.GlueingUnionRight
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Comparison.LoopDynamics
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Comparison.LoopFrames.Spheres
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Comparison.LoopFrames.Squares
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Comparison.TorusJoin

/-!
# The loop frame exists

The surface cut along the second curve is a sphere, so a sphere with three points, carrying the
first point of the cut and the point at which the three-pointed sphere is glued, splits off it.
With the glued sphere beside it this gives the four-pointed sphere, glued into the cut surface of
the surface with two more points.  The double half turn of that sphere is isotopic to the identity
off the first and last point, so its lift is isotopic to the identity of the closed surface and
carries the first curve to a chained one.

## Main results

* `FarTopology.ConformalBlocks.SkeinVacua.nonempty_loopFrame`: the frame as the torus step takes it
-/

open BordismB BordismB.MarkedSurface AlgebraicTopology Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks.SkeinVacua

/-- **A pair of points can be pushed round a cut into a sphere**, and carries a second cut into a
sphere to one chained with it, on a surface of genus at most one. -/
theorem nonempty_loopFrame_of_isSphere {Y : MarkedSurface}
    (hY : HasRankLE 1 Y) (A B : SurfaceCut Y) (hA : IsSphere A.source) (hB : IsSphere B.source)
    (r : Y.points) {p q : ((standardSphere 3).union (standardSphere 3)).points}
    {c : Module.RaySpace (TangentSpace (𝓡 2)
        (p : ((standardSphere 3).union (standardSphere 3)).surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2)
        (q : ((standardSphere 3).union (standardSphere 3)).surface.carrier))}
    (G : ((standardSphere 3).union (standardSphere 3)).Glueing p q c (standardSphere 4))
    (hG : ∀ j : Fin 4, (∃ x, G.collapse (standardNumbering 4 j).1 = Sum.inl x) ↔ j = 0 ∨ j = 3) :
    Nonempty (LoopFrame A B r G) := by
  classical
  let W := standardSphere 3
  have hW : IsSphere W := isSphere_markedSphere _ _
  have hW4 : IsSphere (standardSphere 4) := isSphere_markedSphere _ _
  -- the points of the two spheres
  obtain ⟨w, z, hwz⟩ := exists_summands G hG
  have hover : ∀ j : Fin 4, j = 0 ∨ j = 3 → ∃ x : W.points, x ≠ w ∧
      G.collapse (standardNumbering 4 j).1 = Sum.inl x.1 := fun j hj => by
    obtain ⟨x, hx⟩ := (hG j).2 hj
    obtain ⟨hns, hm⟩ := (G.mem_points_iff _).1 (standardNumbering 4 j).2
    have hmt := G.bijOn_collapse.mapsTo hns
    rw [hx] at hm hmt
    refine ⟨⟨x, Finset.inl_mem_disjSum.1 hm⟩, fun e => hmt ?_, hx⟩
    rcases hwz with ⟨rfl, -⟩ | ⟨-, rfl⟩
    · exact Or.inl (congrArg Sum.inl (congrArg Subtype.val e))
    · exact Or.inr (congrArg Sum.inl (congrArg Subtype.val e))
  obtain ⟨w₀, hw₀, hG₀⟩ := hover 0 (Or.inl rfl)
  obtain ⟨w₃, hw₃, hG₃⟩ := hover 3 (Or.inr rfl)
  have hw₀₃ : w₀ ≠ w₃ := fun e => absurd ((standardNumbering 4).injective (Subtype.ext
    (G.bijOn_collapse.injOn ((G.mem_points_iff _).1 (standardNumbering 4 0).2).1
      ((G.mem_points_iff _).1 (standardNumbering 4 3).2).1
      (hG₀.trans ((congrArg (fun x : W.points => Sum.inl x.1) e).trans hG₃.symm))))) (by decide)
  -- the point of the second cut over `r`
  let rB : B.target.points := ⟨B.diffeo.1 r, (B.diffeo.2.apply_mem_points_iff _).2 r.2⟩
  let r' : B.source.points := ⟨B.glueing.collapse rB, ((B.glueing.mem_points_iff _).1 rB.2).2⟩
  have hr' := B.glueing.bijOn_collapse.mapsTo ((B.glueing.mem_points_iff _).1 rB.2).1
  have hr'f : B.fst ≠ r' := fun e => hr' (Or.inl (congrArg Subtype.val e).symm)
  have hr's : B.snd ≠ r' := fun e => hr' (Or.inr (congrArg Subtype.val e).symm)
  -- the three-pointed sphere split off, and the other beside it
  obtain ⟨R, t, dB, GB, hR, hGBf, hGBr⟩ :=
    exists_glueing_threeSphere hB hr'f hw₀ hw₀₃ hw₃.symm
  obtain ⟨cI, GI, hGI⟩ := exists_glueing_union GB W
  have := hB.subsingleton_cohomology
  have := hW.subsingleton_cohomology
  have := subsingleton_cohomology_union B.source W
  let σ : Morphism.MarkedDiffeo ((R.union W).union W) (R.union (W.union W)) :=
    ⟨ClosedOrientedManifold.sumAssoc _ _ _, isMarkedDiffeo_sumAssoc _ _ _⟩
  obtain ⟨iL, iR, cInner, inner, hiL, hiR, hinner⟩ := exists_glueing_of_source_markedDiffeo GI σ
  have hinl : ∀ (x : B.source.surface.carrier) (y : (R.union W).surface.carrier),
      GB.collapse x = y → inner.collapse (Sum.inl x) = σ.1 (Sum.inl y) := fun x y h =>
    (hinner _).trans (congrArg σ.1 ((hGI _).trans (congrArg Sum.inl h)))
  have hinr : ∀ x : W.surface.carrier, inner.collapse (Sum.inr x) = Sum.inr (Sum.inr x) :=
    fun x => (hinner _).trans (congrArg σ.1 (hGI _))
  obtain ⟨cS, split, hsplit⟩ := exists_glueing_union_right (T := R) G
  have hsl : split.collapse (R.sumInl (standardSphere 4) t) = iL := (hsplit _).trans hiL
  have hsr : split.collapse (R.sumInr (standardSphere 4) (standardNumbering 4 3)) = iR :=
    (hsplit _).trans ((congrArg Sum.inr hG₃).trans hiR)
  -- the glued points
  let sumA₀ := exists_glueing_union A.glueing W
  obtain ⟨cA, GA, hGA⟩ := sumA₀
  let sumA : SumCut A W := ⟨cA, GA, hGA, hA.2.union hW.2⟩
  obtain ⟨cB, GB', hGB'⟩ := exists_glueing_union B.glueing W
  let sumB : SumCut B W := ⟨cB, GB', hGB', hB.2.union hW.2⟩
  obtain ⟨tl, tr, sl, sr, hisl, hisr, htl, htr, ht, hs⟩ :
      ∃ (tl tr : (B.target.union W).points) (sl sr : (B.source.union W).points),
      inner.collapse sl = R.sumInr (W.union W) p ∧ inner.collapse sr = R.sumInr (W.union W) q ∧
      GB'.collapse tl = sl ∧ GB'.collapse tr = sr ∧
      ((tl = sumInl B.target W rB ∧ tr = sumInr B.target W z) ∨
        (tl = sumInr B.target W z ∧ tr = sumInl B.target W rB)) ∧
      ((sl = sumInl B.source W r' ∧ sr = sumInr B.source W z) ∨
        (sl = sumInr B.source W z ∧ sr = sumInl B.source W r')) := by
    rcases hwz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨sumInl _ _ rB, sumInr _ _ z, sumInl _ _ r', sumInr _ _ z, hinl _ _ hGBr, hinr _,
        hGB' _, hGB' _, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨sumInr _ _ z, sumInl _ _ rB, sumInr _ _ z, sumInl _ _ r', hinr _, hinl _ _ hGBr,
        hGB' _, hGB' _, Or.inr ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
  -- the two orders of glueing
  obtain ⟨Z, cZ, GZ, hZ⟩ := exists_glueing_union_isSphere hR hW4 t (standardNumbering 4 3)
  have := hZ.subsingleton_cohomology
  have hmL := split.bijOn_collapse.mapsTo
    ((split.mem_points_iff _).1 (R.sumInl (standardSphere 4) t).2).1
  have hmR := split.bijOn_collapse.mapsTo
    ((split.mem_points_iff _).1 (R.sumInr (standardSphere 4) (standardNumbering 4 3)).2).1
  rw [hsl] at hmL
  rw [hsr] at hmR
  obtain ⟨cO, cGS, outer, GS, hcomm⟩ := exists_doubleGlueing split inner GZ
    ⟨fun e => hmL (.inl (congrArg Subtype.val e).symm),
      fun e => hmR (.inl (congrArg Subtype.val e).symm),
      fun e => hmL (.inr (congrArg Subtype.val e).symm),
      fun e => hmR (.inr (congrArg Subtype.val e).symm)⟩ hsl hsr hisl hisr
  -- the new points of the cut
  obtain ⟨fst, hfst, -⟩ := outer.existsUnique_collapse_eq
    (R.sumInr (standardSphere 4) (standardNumbering 4 0))
    (fun e => Sum.inr_ne_inl (congrArg Subtype.val e))
    (fun e => absurd ((standardNumbering 4).injective
      (Subtype.ext (Sum.inr_injective (congrArg Subtype.val e)))) (by decide))
  have hGSfst : GS.collapse fst = Sum.inl B.fst.1 := by
    obtain ⟨hns, -⟩ := (outer.mem_points_iff _).1 fst.2
    have hnsS : outer.collapse fst ∉ range split.seam :=
      ((split.mem_points_iff _).1 ((outer.mem_points_iff _).1 fst.2).2).1
    refine inner.bijOn_collapse.injOn
      ((inner.mem_points_iff _).1 ((GS.mem_points_iff _).1 fst.2).2).1
      ((inner.mem_points_iff _).1 (sumInl B.source W B.fst).2).1 ?_
    rw [← hcomm _ hns hnsS, hfst, hsplit, hinl _ _ hGBf]
    exact congrArg Sum.inr hG₀
  obtain ⟨snd, hsnd, -⟩ := GS.existsUnique_collapse_eq (sumInl B.source W B.snd)
    (by
      rcases hs with ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [fun e => hr's (Subtype.ext (Sum.inl_injective (congrArg Subtype.val e))),
        fun e => Sum.inl_ne_inr (congrArg Subtype.val e)])
    (by
      rcases hs with ⟨-, rfl⟩ | ⟨-, rfl⟩
      exacts [fun e => Sum.inl_ne_inr (congrArg Subtype.val e),
        fun e => hr's (Subtype.ext (Sum.inl_injective (congrArg Subtype.val e)))])
  have hsnd' : ∀ v, outer.collapse snd ≠ Sum.inr v := fun v hv => by
    obtain ⟨hns, hm⟩ := (outer.mem_points_iff _).1 snd.2
    have h := hcomm _ hns ((split.mem_points_iff _).1 hm).1
    obtain ⟨hBns, hBm⟩ := (GB.mem_points_iff _).1 B.snd.2
    have hBt := GB.bijOn_collapse.mapsTo hBns
    rw [hv, show GS.collapse snd = Sum.inl B.snd.1 from hsnd] at h
    replace h := (hsplit _).symm.trans h
    rcases hB' : GB.collapse B.snd with x | x
    · rw [hinl _ _ hB'] at h
      exact Sum.inr_ne_inl h
    rw [hB'] at hBm hBt
    let x' : W.points := ⟨x, Finset.inr_mem_disjSum.1 hBm⟩
    have hx₃ : x' ≠ w₃ := fun e => hBt (Or.inr (congrArg Sum.inr (congrArg Subtype.val e)))
    have hx : ∀ (b : B.source.points) (y : W.points), GB.collapse b = Sum.inr y.1 → B.snd ≠ b →
        x' ≠ y := fun b y hby hb e => hb (Subtype.ext
      (GB.bijOn_collapse.injOn hBns ((GB.mem_points_iff _).1 b.2).1
        (hB'.trans ((congrArg Sum.inr (congrArg Subtype.val e)).trans hby.symm))))
    have h₀ : x' ≠ w₀ := hx _ _ hGBf fun e => B.glueing.isGlueingMap.1 e.symm
    have h₁ : x' ≠ w := hx _ _ hGBr hr's
    have hfin : ∀ a b c d : Fin 3, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → False :=
      fun a b c d => by omega
    have hi := (standardNumbering 3).symm.injective
    exact hfin _ _ _ _ (hi.ne h₀) (hi.ne h₁) (hi.ne hx₃) (hi.ne hw₀) (hi.ne hw₀₃) (hi.ne hw₃.symm)
  -- the surface with two more points
  have hBt : HasRankLE 1 B.target := (hasRankLE_iff B.diffeo 1).1 hY
  obtain ⟨T, cT, GT, cN, GN, hT, hcommB⟩ := exists_square sumB.cut GS hZ B.glueing hB
    (left := tl) (right := tr) htl htr (fst := fst) (snd := snd) hGSfst hsnd
  obtain ⟨L', hL', u, v, a, L, hu, hv, -⟩ := exists_glueing_pullback GT sumB.cut.diffeo
  obtain ⟨e, he⟩ := exists_isGluedMorphism L GT sumB.cut.diffeo hu hv
  let U : MarkedSurface := { T with lagrangian := L', isIntegralLagrangian := hL' }
  have hinv : ∀ (x : (Y.union W).points) (y : sumB.cut.target.surface.carrier),
      sumB.cut.diffeo.1 x = y → ∀ x' : (Y.union W).points, sumB.cut.diffeo.1 x' = y → x = x' :=
    fun x y h x' h' => Subtype.ext (sumB.cut.diffeo.1.injective (h.trans h'.symm))
  have huv : (u = sumInl Y W r ∧ v = sumInr Y W z) ∨ (u = sumInr Y W z ∧ v = sumInl Y W r) := by
    rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hinv _ _ hu _ rfl, hinv _ _ hv _ rfl⟩
    · exact Or.inr ⟨hinv _ _ hu _ rfl, hinv _ _ hv _ rfl⟩
  let liftB : CutLift sumB.cut L :=
    { target := T
      source := Z
      left := tl
      right := tr
      targetMap := cT
      glueTarget := GT
      sourceLeft := sl
      sourceRight := sr
      sourceMap := cGS
      glueSource := GS
      fst := fst
      snd := snd
      glueingMap := cN
      glueing := GN
      diffeo := e
      isGlued := he
      collapse_fst := hGSfst
      collapse_snd := hsnd
      collapse_left := htl
      collapse_right := htr
      collapse_comm := hcommB
      hasRankLE_source := hZ.2 }
  -- the first cut there
  let rA : A.target.points := ⟨A.diffeo.1 r, (A.diffeo.2.apply_mem_points_iff _).2 r.2⟩
  let a' : A.source.points := ⟨A.glueing.collapse rA, ((A.glueing.mem_points_iff _).1 rA.2).2⟩
  have ha' := A.glueing.bijOn_collapse.mapsTo ((A.glueing.mem_points_iff _).1 rA.2).1
  obtain ⟨al, ar, hal, har, haor⟩ : ∃ al ar : (A.source.union W).points,
      GA.collapse (sumA.cut.diffeo.1 u) = al ∧ GA.collapse (sumA.cut.diffeo.1 v) = ar ∧
      ((al = sumInl A.source W a' ∧ ar = sumInr A.source W z) ∨
        (al = sumInr A.source W z ∧ ar = sumInl A.source W a')) := by
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨sumInl _ _ a', sumInr _ _ z, hGA _, hGA _, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨sumInr _ _ z, sumInl _ _ a', hGA _, hGA _, Or.inr ⟨rfl, rfl⟩⟩
  obtain ⟨ZA, cZA, GZA, hZA⟩ := exists_glueing_union_isSphere_of_or hA hW a' z haor
  have hoffA : ∀ x : A.source.points, x ≠ a' →
      sumInl A.source W x ≠ al ∧ sumInl A.source W x ≠ ar := fun x hx => by
    rcases haor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> constructor <;> intro e <;>
      first
        | exact hx (Subtype.ext (Sum.inl_injective (congrArg Subtype.val e)))
        | exact Sum.inl_ne_inr (congrArg Subtype.val e)
  obtain ⟨liftA, hAconn⟩ := exists_cutLift_of_sphere sumA.cut L GZA hZA B.glueing hB hal har
    (hoffA _ fun e => ha' (Or.inl (congrArg Subtype.val e).symm))
    (hoffA _ fun e => ha' (Or.inr (congrArg Subtype.val e).symm))
  -- the push
  have := hZ.1
  have hTconn : ConnectedSpace T.surface.carrier := connectedSpace_of_glueing GN
  have : ConnectedSpace U.surface.carrier := hTconn
  have : ConnectedSpace liftA.cut.source.surface.carrier := hAconn
  obtain ⟨upper, lower, hupper, hlower, hchain⟩ :=
    exists_loopPush (U := U) (hT 1 hBt) liftB.cut liftA.cut t outer hfst (by
      rcases hx : outer.collapse snd with x | x
      · exact ⟨x, hx.symm⟩
      · exact absurd hx (hsnd' x))
  exact ⟨{
    sumA := sumA
    sumB := sumB
    target := U
    left := u
    right := v
    glueingMap := a
    glueing := L
    glued_points := ⟨z, hwz.elim (fun h => Or.inr h.2.symm) (fun h => Or.inl h.1.symm), huv⟩
    liftA := liftA
    liftB := liftB
    upper := upper
    lower := lower
    isGluedPush := hupper
    chain := hchain
    rest := R
    restPoint := t
    splitMap := cS
    split := split
    split_collapse := hsplit
    outerMap := cO
    outer := outer
    outer_fst := hfst
    isGluedLower := hlower
    innerLeft := iL
    innerRight := iR
    innerMap := cInner
    inner := inner
    inner_right := fun x => hinr x.1
    split_left := hsl
    split_right := hsr
    inner_fst := hisl
    inner_snd := hisr
    inner_comm := hcomm }⟩

/-- **Two points can be pushed round the second of two cuts which cross once**, in a frame on the
surface with two more points. -/
theorem nonempty_loopFrame {S : MarkedSurface} (hc : ConnectedSpace S.surface.carrier)
    (hS : HasRankLE 1 S) (A B : SurfaceCut S) (hA : HasRankLE 0 A.source)
    (hB : HasRankLE 0 B.source) (h : CrossesOnce A.curve B.curve) (r : S.points)
    {p q : ((standardSphere 3).union (standardSphere 3)).points}
    {c : Module.RaySpace (TangentSpace (𝓡 2)
        (p : ((standardSphere 3).union (standardSphere 3)).surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2)
        (q : ((standardSphere 3).union (standardSphere 3)).surface.carrier))}
    (G : ((standardSphere 3).union (standardSphere 3)).Glueing p q c (standardSphere 4))
    (_ : Set.range G.seam = {x | x.1 1 = x.1 2})
    (hG : ∀ j : Fin 4, (∃ x, G.collapse (standardNumbering 4 j).1 = Sum.inl x) ↔ j = 0 ∨ j = 3) :
    Nonempty (LoopFrame A B r G) := by
  obtain ⟨hA', hB'⟩ := connectedSpace_source_of_crossesOnce A B h
  exact nonempty_loopFrame_of_isSphere hS A B ⟨hA', hA⟩ ⟨hB', hB⟩ r G hG

end FarTopology.ConformalBlocks.SkeinVacua

end
