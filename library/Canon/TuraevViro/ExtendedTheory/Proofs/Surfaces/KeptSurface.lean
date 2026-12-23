/-
Surfaces glued onto one kept triangulated surface with circles of any pattern.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Horizontal.Proofs.InsertionSquare
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.EndShear
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.ExactGlue
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.RimOfEnd
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Sheared

/-!
# Surfaces glued onto one kept surface

Let a surface `h` between two curves be given, with a marked triangulation of class `C¹` of the
first and any triangulation of the second.  A piece of `h`, collared at the first curve and
sheared along the second, is kept: onto it every triangulated surface ending in the marked curve
is glued exactly, into a chord-free triangulation which cuts the second curve as prescribed and
is the union of the given surface, the piece and the prism between them.

## Main definitions

* `TuraevViro.Surfaces.IsKeptGluing`: a surface glued onto the kept one.

## Main results

* `TuraevViro.Surfaces.exists_keptGluing`: **the kept surface and all gluings onto it.**
* `TuraevViro.Surfaces.IsKeptGluing.exists_isBanded`: the glued surfaces are banded.
-/

open Set Function BordismB DefectTQFT AbstractSimplicialComplex PreAbstractSimplicialComplex
open Relation TriangulationB ShortProofs.TuraevViroExtended TuraevViro.Excision
open ShortProofs.TuraevViroExtended.Pieces (MarkedCurve Piece)
open scoped Manifold ContDiff

noncomputable section

namespace TuraevViro.Surfaces

variable {M N : BordismB.ClosedOrientedManifold 1}
  {S : BordismB (BordismB.ClosedOrientedManifold.empty 1) M}
  {κ ι : Type} {q : κ → M.carrier} {p : ι → N.carrier} {h : BordismB M N}

/-- A map of one triangulated surface into another which is given on points by a map preserving
the orientation on the interior keeps positive orderings. -/
theorem isPositiveOrdering_map {X Y : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] [IsManifold (𝓡∂ 2) 1 X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace 2) Y] [IsManifold (𝓡∂ 2) 1 Y]
    {o : Manifold.Orientation (𝓡∂ 2) X} {o' : Manifold.Orientation (𝓡∂ 2) Y}
    {T : TriangulationB X} {T' : TriangulationB Y} {g : Fin T.numVertices → Fin T'.numVertices}
    {j : X → Y} (hg : Injective g) (hmem : ∀ s ∈ T.faces, s.image g ∈ T'.faces)
    (hpt : ∀ (y : T.complex.stdRealization) (y' : T'.complex.stdRealization),
      (∀ v, (y' : Fin T'.numVertices → ℝ) (g v) = (y : Fin T.numVertices → ℝ) v) →
        T'.toHomeomorph y' = j (T.toHomeomorph y))
    (hj : ∀ w, (𝓡∂ 2).IsInteriorPoint w →
      MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) j w ∧ o.PreservesAt o' j w)
    {v : Fin (2 + 1) → Fin T.numVertices} (hv : T.IsPositiveOrdering o v) :
    T'.IsPositiveOrdering o' (g ∘ v) := by
  classical
  obtain ⟨hi, hs, F, hF, hFp⟩ := hv
  have hs' : Finset.univ.image (g ∘ v) ∈ T'.faces :=
    Finset.image_image (f := v) (g := g) ▸ hmem _ hs
  refine ⟨hg.comp hi, hs', j ∘ F, fun t => ?_, fun t => ?_⟩
  · refine (congrArg j (hF t)).trans (hpt _ _ fun u => ?_).symm
    show (stdSimplex.map (g ∘ v) (barycentric t) : Fin T'.numVertices → ℝ) (g u) = _
    rw [← stdSimplex.map_comp_apply]
    show (stdSimplex.map g (stdSimplex.map v (barycentric t)) : Fin T'.numVertices → ℝ) (g u) = _
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_eq_single u
      (fun w hw hne => absurd (hg (Finset.mem_filter.1 hw).2) hne) (by simp)]
  · have hFd := mdifferentiableAt_of_preservesAt (hFp t)
    obtain ⟨L, hL, -⟩ := id (hFp t)
    have hint : (𝓡∂ 2).IsInteriorPoint (F t) :=
      MDifferentiableAt.isInteriorPoint_of_surjective_mfderiv hFd
        (fun x => ⟨L.symm x, (hL _).symm.trans (L.apply_symm_apply x)⟩)
        BoundarylessManifold.isInteriorPoint
    exact (hj _ hint).2.comp (hFp t) (hj _ hint).1 hFd

variable {A₁ : MarkedCurve M} {B₁ : MarkedCurve N}

open Classical in
/-- The surface `U` is glued from `T`, whose end is `ιA`, and the piece `P₀`, carried by `e₀`
into the kept triangulation `R` with bottom `bot`: exactly at `T` and `R`, banded between `T` and
`P₀`, chord-free, cutting the outer curve as `Tb` does. -/
structure IsKeptGluing (P₀ : Piece A₁ B₁ h) (R : TriangulationB h.carrier)
    (e₀ : Fin P₀.T.numVertices → Fin R.numVertices)
    (bot : Fin A₁.triangulation.numVertices → Fin R.numVertices) (Tb : TriangulationB N.carrier)
    (tb : Fin Tb.numVertices → Fin P₀.T.numVertices) (mk : ι → Fin Tb.numVertices)
    (T : SurfaceTriangulation false S q)
    (ιA : Fin A₁.triangulation.numVertices → Fin T.triangulation.numVertices)
    (U : SurfaceTriangulation false (glue S h) p)
    (e : Fin T.triangulation.numVertices → Fin U.triangulation.numVertices)
    (iR : Fin R.numVertices → Fin U.triangulation.numVertices) : Prop where
  exact_gluing : IsExactGluing T R U (glueL S h) (glueR S h) e iR
  strictMono_piece : StrictMono (iR ∘ e₀)
  lt : ∀ x y, iR (e₀ x) < e y
  cover : ∀ v, v ∈ range e ∨ v ∈ range (iR ∘ e₀)
  rim_eq : e ∘ ιA = iR ∘ bot
  image_piece_mem : ∀ s ∈ P₀.T.faces, s.image (iR ∘ e₀) ∈ U.triangulation.faces
  band_mem : ∀ s ∈ A₁.triangulation.prismFaces,
    s.image (Fin.addCases (e ∘ ιA) ((iR ∘ e₀) ∘ P₀.ι₀)) ∈ U.triangulation.faces
  cases : ∀ s ∈ U.triangulation.faces, (∃ t ∈ T.triangulation.faces, t.image e = s) ∨
    (∃ t ∈ P₀.T.faces, t.image (iR ∘ e₀) = s) ∨
      ∃ t ∈ A₁.triangulation.prismFaces,
        t.image (Fin.addCases (e ∘ ιA) ((iR ∘ e₀) ∘ P₀.ι₀)) = s
  positive_part : ∀ a b c, T.triangulation.IsPositiveOrdering S.orientation ![a, b, c] →
    U.triangulation.IsPositiveOrdering (glue S h).orientation ![e a, e b, e c]
  positive_piece : ∀ a b c, ![a, b, c] ∈ positive P₀.bend →
    U.triangulation.IsPositiveOrdering (glue S h).orientation
      ![iR (e₀ a), iR (e₀ b), iR (e₀ c)]
  rim_part : IsRim T.triangulation.complex.toPreAbstractSimplicialComplex
    {s | T.triangulation.IsPositiveOrdering S.orientation s} A₁.triangulation ιA
  circlePoint_part : ∀ y : A₁.triangulation.complex.stdRealization, T.IsCirclePoint
    (stdSimplex.map ιA ⟨y, A₁.triangulation.complex.realization_subset_stdSimplex y.2⟩)
    (A₁.triangulation.toHomeomorph y)
  coherent : IsCoherent U.triangulation.complex.toPreAbstractSimplicialComplex
    {s | U.triangulation.IsPositiveOrdering (glue S h).orientation s}
  coherent_part : IsCoherent T.triangulation.complex.toPreAbstractSimplicialComplex
    {s | T.triangulation.IsPositiveOrdering S.orientation s}
  free_off : ∀ d : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
    IsFree {s | U.triangulation.IsPositiveOrdering (glue S h).orientation s} d →
      ∀ u, d.1.1 ≠ e (ιA u) ∧ d.1.1 ≠ iR (e₀ (P₀.ι₀ u))
  isChordFree : U.IsChordFree
  circlePoint : ∀ y : Tb.complex.stdRealization, U.IsCirclePoint
    (stdSimplex.map ((iR ∘ e₀) ∘ tb)
      ⟨y, Tb.complex.realization_subset_stdSimplex y.2⟩) (Tb.toHomeomorph y)
  marked_eq : ∀ j, U.marked j = iR (e₀ (tb (mk j)))

open Classical in
/-- **The kept surface and all gluings onto it.** -/
theorem exists_keptGluing (hN : HasRegularArcs N.carrier) [Fintype ι] (A₁ : MarkedCurve M)
    (h : BordismB M N) (Tb : TriangulationB N.carrier) (col : Fin Tb.numVertices → ι)
    (mk : ι → Fin Tb.numVertices) (hmk : ∀ j, col (mk j) = j)
    (hp : ∀ j, Tb.toHomeomorph (Tb.complex.vertex (mk j)) = p j)
    (hadj : ∀ u x, {u, x} ∈ Tb.faces → col u = col x)
    (hconn : ∀ u x, col u = col x → ReflTransGen (fun a b => {a, b} ∈ Tb.faces) u x) :
    ∃ (eb : Tb.complex.stdRealization ≃ₜ Tb.complex.stdRealization)
      (hC1 : (reparametrise Tb eb.symm).IsOfClass (𝓡 1) 1)
      (hs : ∀ j, (reparametrise Tb eb.symm).simplex {mk j} = {p j})
      (P₀ : Piece A₁ (⟨reparametrise Tb eb.symm, hC1, ι, p, mk, hs, col, hmk, hadj, hconn⟩ :
        MarkedCurve N) h)
      (R : TriangulationB h.carrier) (e₀ : Fin P₀.T.numVertices → Fin R.numVertices)
      (bot : Fin A₁.triangulation.numVertices → Fin R.numVertices),
      ∀ {κ : Type} {q : κ → M.carrier} {S : BordismB (BordismB.ClosedOrientedManifold.empty 1) M}
        {T₀ : TriangulationB (BordismB.ClosedOrientedManifold.empty 1).carrier}
        (T : SurfaceTriangulation false S q) (A : FullEndsTriangulation S T₀ A₁.triangulation),
        T.triangulation = A.T →
          ∃ (ιA : Fin A₁.triangulation.numVertices → Fin T.triangulation.numVertices)
            (U : SurfaceTriangulation false (glue S h) p)
            (e : Fin T.triangulation.numVertices → Fin U.triangulation.numVertices)
            (iR : Fin R.numVertices → Fin U.triangulation.numVertices),
            IsKeptGluing P₀ R e₀ bot Tb P₀.ι₁ mk T ιA U e iR := by
  obtain ⟨F, eb, hSb, hFd, heb, hC1⟩ := exists_straightening_families hN Tb
  have hvert : ∀ v, eb.symm (Tb.complex.vertex v) = Tb.complex.vertex v := fun v => by
    refine eb.symm_apply_eq.2 (Subtype.ext ?_)
    rw [heb, hSb.map_eq_self (s := {v})
      (by rw [coe_vertex]; exact single_mem_closedFace (by simp))
      fun x hx h₁ h₂ => hSb.ne x hx (by rw [Finset.mem_singleton.1 h₁, Finset.mem_singleton.1 h₂])]
  have hvertex : ∀ (v : Fin Tb.numVertices) (y : Tb.complex.stdRealization),
      (y : Fin Tb.numVertices → ℝ) ∈ closedFace {v} → y = Tb.complex.vertex v := fun v y hy =>
    Subtype.ext (funext fun w => by
      rw [vertex_apply]
      split_ifs with hw
      · subst hw
        have h1 := hy.1.2
        rwa [Fintype.sum_eq_single w fun i hi => hy.2 i (by simpa using hi)] at h1
      · exact hy.2 w (by simpa using hw))
  have hs : ∀ j, (reparametrise Tb eb.symm).simplex {mk j} = {p j} := fun j => by
    ext z
    refine ⟨?_, ?_⟩
    · rintro ⟨y, hy, rfl⟩
      obtain rfl := hvertex _ y hy
      exact (congrArg Tb.toHomeomorph (hvert _)).trans (hp j)
    · rintro rfl
      exact ⟨Tb.complex.vertex (mk j), by
        rw [mem_preimage, coe_vertex]; exact single_mem_closedFace (Finset.mem_singleton_self _),
        (congrArg Tb.toHomeomorph (hvert _)).trans (hp j)⟩
  let B₁ : MarkedCurve N :=
    ⟨reparametrise Tb eb.symm, hC1, ι, p, mk, hs, col, hmk, hadj, hconn⟩
  obtain ⟨P₀⟩ := Pieces.nonempty_piece A₁ B₁ h
  obtain ⟨B, e₀, j, he₀, hB₁, hcovB, hlast, hmemB, hbandB, hfacesB, happlyB, hj⟩ :=
    FullEndsTriangulation.exists_collaredIn_last P₀.toFullEndsTriangulation A₁.isOfClass
  obtain ⟨eB, hSB, heB, -⟩ := exists_endShear hSb heb B
  refine ⟨eb, hC1, hs, P₀, reparametrise B.T eB, e₀, B.ι₀, fun {κ q S T₀} T A hTA => ?_⟩
  obtain ⟨C, gA, gB, hgA, hgB, hmid, hcov, hin, hlt, -, hι₁, hmemA, hmemC, hcases, hfull, happA,
    happB⟩ := FullEndsTriangulation.exists_glued_kept (isGluing_glueL_glueR S h) A B fun v hv u =>
    by
      rcases hcovB v with ⟨x, rfl⟩ | hx
      exacts [hlast x u, absurd hx hv]
  obtain ⟨eC, hSC, heC, hpointC⟩ := exists_endShear hSb heb C
  obtain ⟨⟨K, sm, mk', sim, D⟩, hK⟩ := exists_surfaceTriangulation C hC1 (p := p) col mk hmk hs
    hadj hconn
  dsimp only at hK
  subst hK
  have hF : ∀ x ∈ (edges Tb).image (Prod.map C.ι₁ C.ι₁), ∀ r s, 0 < r → ∃ D : ℝ, 0 < D ∧
      ContDiffAt ℝ 1 (uncurry (pushFamily C.ι₁ F x)) (r, s) ∧
        HasDerivAt (pushFamily C.ι₁ F x r) D s := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    rw [pushFamily_map C.strictMono₁.injective]
    exact hFd y hy
  obtain ⟨U, hU⟩ := exists_sheared
    (T := (⟨C.T, sm, mk', sim, D⟩ : SurfaceTriangulation false (glue S h) p)) hSC hF heC
  obtain ⟨KU, smU, mkU, simU, DU⟩ := U
  dsimp only at hU
  subst hU
  obtain ⟨KT, smT, mkT, simT, DT⟩ := T
  dsimp only at hTA
  subst hTA
  have hiff : ∀ v : Fin (2 + 1) → Fin C.T.numVertices,
      (reparametrise C.T eC).IsPositiveOrdering (glue S h).orientation v ↔
        C.T.IsPositiveOrdering (glue S h).orientation v :=
    hSC.isPositiveOrderingOver_iff hF heC le_rfl
  have hset : {s | (reparametrise C.T eC).IsPositiveOrdering (glue S h).orientation s} =
      positive C := Set.ext hiff
  have hgR : StrictMono (gB ∘ e₀) := hgB.comp he₀
  have hne₁ : ∀ x u, gA x ≠ gB (B.ι₁ u) := fun x u hxu => by
    obtain ⟨a, ha⟩ := hin _ ⟨x, hxu⟩
    exact B.ne a u ha
  have hltR : ∀ x z, gB (e₀ x) < gA z := fun x z => hlt _ (fun hr => by
    obtain ⟨a, ha⟩ := hin _ hr
    exact (hlast x a).ne' ha) z
  have hfixA : ∀ (x : A.T.complex.stdRealization) (y : C.T.complex.stdRealization),
      (y : Fin C.T.numVertices → ℝ) = extend gA (x : Fin A.T.numVertices → ℝ) 0 → eC y = y :=
    fun x y hy => by
      obtain ⟨s, hs', hys⟩ := mem_iUnion₂.1 x.2
      have hys' : (y : Fin C.T.numVertices → ℝ) ∈ closedFace (s.image gA) :=
        ⟨C.T.complex.realization_subset_stdSimplex y.2, fun v hv => by
          rw [hy]
          by_cases hr : ∃ u, gA u = v
          · obtain ⟨u, rfl⟩ := hr
            rw [hgA.injective.extend_apply]
            exact hys.2 u fun hu => hv (Finset.mem_image_of_mem _ hu)
          · exact extend_apply' _ _ _ hr⟩
      refine Subtype.ext ((heC y).trans (hSC.map_eq_self hys' fun x hx h₁ _ => ?_))
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨w, -, hw⟩ := Finset.mem_image.1 h₁
      exact hne₁ w z.1 (hw.trans (congrFun hι₁ z.1))
  have hbandeq : gB ∘ Fin.addCases B.ι₀ (e₀ ∘ P₀.ι₀) =
      Fin.addCases (gA ∘ A.ι₁) ((gB ∘ e₀) ∘ P₀.ι₀) := funext fun v => by
    induction v using Fin.addCases with
    | left u => simp only [Function.comp_apply, Fin.addCases_left]; exact (congrFun hmid u).symm
    | right u => simp only [Function.comp_apply, Fin.addCases_right]
  have hιC : C.ι₁ = (gB ∘ e₀) ∘ P₀.ι₁ := by rw [hι₁, hB₁]; rfl
  have hcircle : ∀ y : Tb.complex.stdRealization,
      SurfaceTriangulation.IsCirclePoint
        (⟨reparametrise C.T eC, smU, mkU, simU, DU⟩ :
          SurfaceTriangulation false (glue S h) p)
        (stdSimplex.map C.ι₁ ⟨y, Tb.complex.realization_subset_stdSimplex y.2⟩)
        (Tb.toHomeomorph y) := fun y => (hpointC y).imp fun _ hy => hy.trans (by
    show (glue S h).outCollar _ = (glue S h).outCollar _
    rw [halfLineMk_zero_eq (t := (⟨0, le_rfl⟩ : EuclideanHalfSpace 1)) rfl])
  have hpreA : ∀ w, (𝓡∂ 2).IsInteriorPoint w →
      MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (glueL S h) w ∧
        S.orientation.PreservesAt (glue S h).orientation (glueL S h) w := fun w hw => by
    have hw' : w ∉ S.outCollar '' {x | x.1.1 0 = 0} := fun hb =>
      (𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint w |>.1 hw
        (show w ∈ (𝓡∂ 2).boundary _ from S.boundary_eq ▸ Or.inr hb)
    exact ⟨((isGluing_glueL_glueR S h).isLocalDiffeomorphAt_left w hw').mdifferentiableAt (by simp),
      (isGluing_glueL_glueR S h).preservesAt_left w hw'⟩
  have hpreR : ∀ w, (𝓡∂ 2).IsInteriorPoint w →
      MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (glueR S h ∘ j) w ∧
        h.orientation.PreservesAt (glue S h).orientation (glueR S h ∘ j) w := fun w hw => by
    obtain ⟨hjd, hjo⟩ := hj w hw
    obtain ⟨L, hL, -⟩ := id hjo
    have hint : (𝓡∂ 2).IsInteriorPoint (j w) :=
      MDifferentiableAt.isInteriorPoint_of_surjective_mfderiv hjd
        (fun x => ⟨L.symm x, (hL _).symm.trans (L.apply_symm_apply x)⟩) hw
    have hw' : j w ∉ h.inCollar '' {x | x.1.1 0 = 0} := fun hb =>
      (𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint (j w) |>.1 hint
        (show j w ∈ (𝓡∂ 2).boundary _ from h.boundary_eq ▸ Or.inl hb)
    have hd := ((isGluing_glueL_glueR S h).isLocalDiffeomorphAt_right _ hw').mdifferentiableAt
      (by simp)
    exact ⟨hd.comp w hjd, ((isGluing_glueL_glueR S h).preservesAt_right _ hw').comp hjo hd hjd⟩
  have hv : ∀ {n n' : ℕ} (g : Fin n → Fin n') a b c, g ∘ ![a, b, c] = ![g a, g b, g c] :=
    fun g a b c => funext fun i => by fin_cases i <;> rfl
  refine ⟨A.ι₁, ⟨reparametrise C.T eC, smU, mkU, simU, DU⟩, gA, gB, {
    exact_gluing := {
      strictMono_part := hgA
      image_part_mem := hmemA
      point_part := fun x hx hy => ?_
      full_part := hfull
      strictMono_kept := hgB
      image_kept_mem := hmemC
      point_kept := fun x hx hy => ?_
      kept_lt := hlt }
    strictMono_piece := hgR
    lt := hltR
    cover := fun v => ?_
    rim_eq := hmid
    image_piece_mem := fun s hs' => Finset.image_image (f := e₀) (g := gB) ▸
      hmemC _ (hmemB s hs')
    band_mem := fun s hs' => ?_
    cases := fun s hs' => ?_
    positive_part := fun a b c hpos => ?_
    positive_piece := fun a b c hpos => ?_
    rim_part := isRim_end A A₁.isOfClass
    circlePoint_part := fun y => ?_
    coherent := hset ▸ isCoherent C hC1
    coherent_part := isCoherent A A₁.isOfClass
    free_off := fun d hd u => ?_
    isChordFree := fun a ha hv' => ?_
    circlePoint := fun y => hιC ▸ hcircle y
    marked_eq := fun i => ?_ }⟩
  · show C.T.toHomeomorph (eC ⟨_, hy⟩) = _
    rw [hfixA ⟨_, hx⟩ ⟨_, hy⟩ (map_eq_extend hgA.injective x)]
    exact happA ⟨_, hx⟩ ⟨_, hy⟩ fun v =>
      (congrFun (map_eq_extend hgA.injective x) _).trans (hgA.injective.extend_apply _ _ v)
  · show C.T.toHomeomorph (eC ⟨_, hy⟩) = _
    refine happB (eB ⟨_, hx⟩) _ fun v => ?_
    have hE : ((edges Tb).image (Prod.map B.ι₁ B.ι₁)).image (Prod.map gB gB) =
        (edges Tb).image (Prod.map C.ι₁ C.ι₁) := by
      rw [Finset.image_image, hι₁]
      rfl
    refine (congrFun (heC ⟨_, hy⟩) (gB v)).trans ?_
    show shearMap _ _ (stdSimplex.map gB x : Fin C.T.numVertices → ℝ) (gB v) = _
    rw [← hE, map_eq_extend hgB.injective x]
    refine ((congrFun (shearMap_push hgB.injective (fun z hz => ?_) _) _).trans
      (hgB.injective.extend_apply _ _ v)).trans (congrFun (heB ⟨_, hx⟩) v).symm
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hz
    rw [pushFamily_map B.strictMono₁.injective, show Prod.map gB gB (Prod.map B.ι₁ B.ι₁ w) =
      Prod.map C.ι₁ C.ι₁ w by rw [hι₁]; rfl, pushFamily_map C.strictMono₁.injective]
  · rcases hcov v with hv' | ⟨x, rfl⟩
    · exact Or.inl hv'
    · rcases hcovB x with ⟨z, rfl⟩ | ⟨u, rfl⟩
      exacts [Or.inr ⟨z, rfl⟩, Or.inl ⟨A.ι₁ u, congrFun hmid u⟩]
  · have h' := hmemC _ (hbandB s hs')
    rw [Finset.image_image] at h'
    exact hbandeq ▸ h'
  · rcases hcases s hs' with hA' | ⟨t, ht, rfl⟩
    · exact Or.inl hA'
    · rcases hfacesB t ht with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
      · exact Or.inr (Or.inl ⟨z, hz, (Finset.image_image (f := e₀) (g := gB)).symm⟩)
      · exact Or.inr (Or.inr ⟨z, hz, hbandeq ▸ (Finset.image_image (g := gB)).symm⟩)
  · rw [← hv gA]
    exact (hiff _).2 (isPositiveOrdering_map hgA.injective hmemA happA hpreA hpos)
  · refine (congrArg (fun s => (reparametrise C.T eC).IsPositiveOrdering (glue S h).orientation s)
      (hv (fun x => gB (e₀ x)) a b c)).mp ?_
    refine (hiff _).2 (isPositiveOrdering_map (j := glueR S h ∘ j) hgR.injective
      (fun s hs' => Finset.image_image (f := e₀) (g := gB) ▸ hmemC _ (hmemB s hs'))
      (fun y y' hy => ?_) hpreR hpos)
    obtain ⟨w, hw⟩ := HQFT.StateSum.exists_extend_mem_stdRealization he₀.injective hmemB y
    have hval : ∀ x, (w : _ → ℝ) (e₀ x) = (y : _ → ℝ) x := fun x =>
      (congrFun hw _).trans (he₀.injective.extend_apply _ _ x)
    rw [happB w y' (TriangulationB.apply_eq_of_comp_eq hgB.injective he₀.injective y w y' hval hy),
      happlyB y w hval]
    rfl
  · obtain ⟨y', hy'⟩ := HQFT.StateSum.exists_extend_mem_stdRealization A.strictMono₁.injective
      (fun s hs' => (A.mem_iff₁ s).2 hs') y
    have he := (map_eq_extend A.strictMono₁.injective
      ⟨y, A₁.triangulation.complex.realization_subset_stdSimplex y.2⟩).trans hy'.symm
    refine ⟨(congrArg (· ∈ A.T.complex.stdRealization) he).mpr y'.2,
      (A.apply₁ y ⟨_, _⟩ fun v => ?_).trans ?_⟩
    · exact (congrFun (he.trans hy') _).trans (A.strictMono₁.injective.extend_apply _ _ v)
    · show S.outCollar _ = S.outCollar _
      rw [halfLineMk_zero_eq (t := (⟨0, le_rfl⟩ : EuclideanHalfSpace 1)) rfl]
  · obtain ⟨u', w, hd', -, -⟩ := exists_of_isFree C (hset ▸ hd)
    have hd₁ : d.1.1 = gB (e₀ (P₀.ι₁ u')) := (congrArg Prod.fst hd').trans (congrFun hιC u')
    refine ⟨fun he => (hltR _ (A.ι₁ u)).ne (hd₁.symm.trans he), fun he => ?_⟩
    exact (P₀.out_lt_in u u').ne (hgR.injective (hd₁.symm.trans he))
  · -- a simplex with all vertices on the circles is a simplex of their triangulation
    have hrange : ∀ v ∈ a, v ∈ range C.ι₁ := fun v hva => by
      obtain ⟨x, z, hxz, hpos⟩ := hv' v hva
      obtain ⟨y, rfl⟩ := Tb.toHomeomorph.surjective z
      obtain rfl := hxz.unique (hcircle y)
      by_contra hr
      refine (hpos v (Finset.mem_singleton_self v)).ne' ?_
      rw [map_eq_extend C.strictMono₁.injective, extend_apply' _ _ _ hr]
      rfl
    set b := Finset.univ.filter fun u => C.ι₁ u ∈ a
    have hba : b.image C.ι₁ = a := (eq_image_filter _ hrange).symm
    obtain ⟨y, -, hy, -⟩ := TriangulationB.exists_barycentre (T := Tb)
      ((C.mem_iff₁ b).1 (hba.symm ▸ ha))
    refine ⟨_, _, hcircle y, fun v hva => ?_⟩
    obtain ⟨u, rfl⟩ := hrange v hva
    rw [map_eq_extend C.strictMono₁.injective, C.strictMono₁.injective.extend_apply]
    exact hy u (Finset.mem_filter.2 ⟨Finset.mem_univ _, hva⟩)
  · -- the marked vertex is the vertex of the marked point
    refine Eq.trans ?_ (congrFun hιC (mk i))
    obtain ⟨hm, hme⟩ := hcircle (Tb.complex.vertex (mk i))
    rw [hp] at hme
    have hsim := simU i
    obtain ⟨z, hz, hze⟩ := hsim.symm.subset (Set.mem_singleton_iff.2 rfl)
    have hval := congrArg Subtype.val ((reparametrise C.T eC).toHomeomorph.injective
      (hze.trans hme.symm))
    by_contra hne
    have h0 := hz.2 (C.ι₁ (mk i)) (fun hmem => hne (Finset.mem_singleton.1 hmem).symm)
    rw [hval] at h0
    refine one_ne_zero (α := ℝ) ?_
    refine Eq.trans ?_ h0
    refine Eq.symm (((congrFun (map_eq_extend C.strictMono₁.injective _) _).trans
      (C.strictMono₁.injective.extend_apply _ _ _)).trans ?_)
    exact (vertex_apply (K := Tb.complex) (mk i) (mk i)).trans (if_pos rfl)

variable {P₀ : Piece A₁ B₁ h} {R : TriangulationB h.carrier}
  {e₀ : Fin P₀.T.numVertices → Fin R.numVertices}
  {bot : Fin A₁.triangulation.numVertices → Fin R.numVertices} {Tb : TriangulationB N.carrier}
  {tb : Fin Tb.numVertices → Fin P₀.T.numVertices} {mk : ι → Fin Tb.numVertices}
  {T : SurfaceTriangulation false S q}
  {ιA : Fin A₁.triangulation.numVertices → Fin T.triangulation.numVertices}
  {U : SurfaceTriangulation false (glue S h) p}
  {e : Fin T.triangulation.numVertices → Fin U.triangulation.numVertices}
  {iR : Fin R.numVertices → Fin U.triangulation.numVertices}

/-- **The glued surface is banded**: its part is the union of the given surface and of the kept
piece, and its circles are the letters of the middle curve. -/
theorem IsKeptGluing.exists_isBanded (hU : IsKeptGluing P₀ R e₀ bot Tb tb mk T ιA U e iR) :
    ∃ nxt : Equiv.Perm (Fin A₁.triangulation.numVertices),
      IsBanded U.triangulation.complex.toPreAbstractSimplicialComplex
        {s | U.triangulation.IsPositiveOrdering (glue S h).orientation s}
        (imageUnion T.triangulation.complex.toPreAbstractSimplicialComplex
          P₀.T.complex.toPreAbstractSimplicialComplex e (iR ∘ e₀))
        (partOrientation {s | U.triangulation.IsPositiveOrdering (glue S h).orientation s}
          (imageUnion T.triangulation.complex.toPreAbstractSimplicialComplex
            P₀.T.complex.toPreAbstractSimplicialComplex e (iR ∘ e₀)))
        (e ∘ ιA) ((iR ∘ e₀) ∘ P₀.ι₀) A₁.letter nxt :=
  let ⟨nxt, _, h⟩ := TuraevViro.Surfaces.exists_isBanded
    (fun _ hs => A₁.triangulation.card_le_of_chartedSpace hs)
    hU.coherent hU.coherent_part P₀.isCoherent hU.exact_gluing.strictMono_part
    hU.strictMono_piece hU.lt hU.cover hU.rim_part.strictMono
    (fun s hs => (hU.rim_part.mem_iff s).2 hs) P₀.isRim_in hU.exact_gluing.image_part_mem
    hU.image_piece_mem hU.band_mem hU.cases hU.positive_part hU.positive_piece hU.free_off
    A₁.letter A₁.letter_eq A₁.connected
  ⟨nxt, h⟩

end TuraevViro.Surfaces
