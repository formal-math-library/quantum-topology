import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.RegionClass
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.SpanningStatePictures
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.SpanningStates

/-!
# States with members of the families at the vertices

The graph of a state shows a turn under two squares in the cube across an edge and squares under a
coupon in the cube of a vertex, and outside one of these closed cubes it forgets what they hold.
In the cube across an edge the colour on both squares of a turn is traded for identities, up to a
non-zero scalar, and in the cube of a vertex a coupon over colours is a combination of coupons from
a family that spans the invariants. So every state through colours with identities on the ends is a
combination of those that have members of the families at the vertices.

## Main definitions

* `Canon.Skein.GraphModel.SpanningFrame.midPicture`, `starPicture`: a state in the two kinds of
  cubes.

## Main statements

* `Canon.Skein.GraphModel.SpanningFrame.graphAgreesWith_midPicture`,
  `Canon.Skein.GraphModel.SpanningFrame.graphAgreesWith_starPicture`: states in the cubes.
* `Canon.Skein.GraphModel.SpanningFrame.classIn_colourState_mem_span`: the combination.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff TensorProduct
open CategoryTheory MonoidalCategory

namespace Canon.Skein

open RibbonExamples (Space)
open RibbonSkeinModule (classIn sum_smul_classIn_eq_zero)

universe w v u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M}
  {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  [BraidedCategory V] [RibbonCategory V] [Preadditive V] {R : Type w} [CommRing R] [Linear R V]
  {K : Type*} [Field K] [Algebra R K] {U : TopologicalSpace.Opens M}

omit [FiniteDimensional ℝ E] [BraidedCategory V] [RibbonCategory V] [Preadditive V] in
/-- A graph that shows in the closed cube step strands and squares which, in the slab of the cube,
draw a diagram agrees there with their picture and outside it with its own part. -/
private lemma graphAgreesWith_of_restrict {φ : Space → M}
    {T : ClosedEmbeddedRibbonGraph V (CouponColour V) I M} {ι κι : Type*} {S : ι → StepStrand V}
    {Q : κι → FlatSquare V (CouponColour V)} {s t : List (TangleEnd V)}
    {D : SlicedTangle V (CouponColour V) s t}
    (hD : IsDrawing ((stepPicture S Q).restrict {z | z 1 ∈ Icc (-1 : ℝ) 1}) D)
    (h : (RibbonPicture.ofGraph T.1).restrict (φ '' closedBox) =
      ((stepPicture S Q).restrict closedBox).map φ) :
    GraphAgreesWith φ ((RibbonPicture.ofGraph T.1).restrict (φ '' closedBox)ᶜ)
      ((stepPicture S Q).restrict {z | z 1 ∈ Icc (-1 : ℝ) 1}) T := by
  set P : SpacePicture V (CouponColour V) := (stepPicture S Q).restrict {z | z 1 ∈ Icc (-1 : ℝ) 1}
  have hmem : P.points ⊆ closedBox := fun z hz j => by
    obtain ⟨h0, h1, h2⟩ := hD.1 z hz
    fin_cases j
    exacts [h0.le, h1, h2.le]
  have hP : (stepPicture S Q).restrict closedBox = P := by
    have hsub : closedBox ⊆ {z : Space | z 1 ∈ Icc (-1 : ℝ) 1} := fun z hz =>
      abs_le.1 ((show ∀ i, |z i| ≤ 1 from hz) 1)
    rw [← RibbonPicture.restrict_restrict (stepPicture S Q) hsub]
    refine Prod.ext (subset_antisymm (fun d hd => hd.1) fun d hd => ⟨hd, ?_⟩)
      (subset_antisymm (fun c hc => hc.1) fun c hc => ⟨hc, ⟨(0, 0), le_rfl, zero_le_one⟩, ?_⟩)
    · exact hmem (.inl ⟨d, hd, rfl⟩)
    · exact hmem (.inr (mem_biUnion hc (mem_range_self _)))
  refine ⟨RibbonPicture.disjoint_points_restrict_compl _ fun c hc p q hp => ?_, ?_, fun d hd _ =>
      ?_⟩
  · have hc' : c ∈ ((RibbonPicture.ofGraph T.1).restrict (φ '' closedBox)).coupons := ⟨hc, p, hp⟩
    rw [h, hP] at hc'
    obtain ⟨c₀, hc₀, rfl⟩ := hc'
    exact mem_image_of_mem φ (hmem (.inr (mem_biUnion hc₀ (mem_range_self q))))
  · rw [← hP, ← h, RibbonPicture.union_restrict_compl]
  · obtain ⟨i, t, ht, r, hr, rfl⟩ := mem_iUnion.1 hd.1
    show (r • _ : Space) 1 ≠ 0
    dsimp only [tangentMapWithin]
    rw [(S i).velocity_band ht]
    have hrate := (S i).rate_pos
    cases hu : (S i).up <;> simp only [hu, cond_true, cond_false] at hrate
    · simp [StepStrand.slope, hr.ne', hrate.ne]
    · simp [StepStrand.slope, hr.ne', hrate.ne']

/-- A relation in a cube between one diagram and a family. -/
private lemma smul_classIn_eq_sum {φ : Space → M} (hφ : IsPositiveEmbedding o φ)
    (hφU : ∀ z, φ z ∈ U) {K₀ : RibbonPicture V (CouponColour V) I M} {n : ℕ}
    {s t : List (TangleEnd V)} {d₀ : SlicedTangle V (CouponColour V) s t}
    {d : Fin n → SlicedTangle V (CouponColour V) s t} {P₀ : SpacePicture V (CouponColour V)}
    {P : Fin n → SpacePicture V (CouponColour V)}
    {T₀ : ClosedEmbeddedRibbonGraph V (CouponColour V) I M}
    {T : Fin n → ClosedEmbeddedRibbonGraph V (CouponColour V) I M} (hT₀ : T₀.1.image ⊆ U)
    (hT : ∀ j, (T j).1.image ⊆ U) (h₀ : IsDrawing P₀ d₀) (ha₀ : GraphAgreesWith φ K₀ P₀ T₀)
    (h : ∀ j, IsDrawing (P j) (d j) ∧ GraphAgreesWith φ K₀ (P j) (T j)) (r : R) (a : Fin n → R)
    (he : r • d₀.eval id (fun _ _ g => g) = ∑ j, a j • (d j).eval id (fun _ _ g => g)) :
    algebraMap R K r • classIn o R K U T₀ hT₀ =
      ∑ j, algebraMap R K (a j) • classIn o R K U (T j) (hT j) := by
  have := sum_smul_classIn_eq_zero (R := R) (K := K) hφ hφU (T := Fin.cons T₀ T)
    (d := Fin.cons d₀ d) (P := Fin.cons P₀ P) (c := Fin.cons (-r) a)
    (hTU := Fin.cases hT₀ hT) (Fin.cases ⟨h₀, ha₀⟩ h)
    (by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, neg_smul, he, neg_add_cancel])
  rw [Fin.sum_univ_succ] at this
  simp only [Fin.cons_zero, Fin.cons_succ, map_neg] at this
  refine neg_add_eq_zero.1 (Eq.trans (congrArg (· + _) ?_) this)
  exact (AddMonoidHom.map_neg ((smulAddHom K _).flip (classIn o R K U T₀ hT₀))
    (algebraMap R K r)).symm

namespace SkeinColours

variable {α : Type*} (C : SkeinColours V R) (c : α → C.Colour × Bool)
  (P : ∀ x, endObject id (C.lineEnd (c x)) ⟶ endObject id (C.lineEnd (c x)))

/-- Squares with colours on a line have the value `endsProj` of the line. -/
theorem eval_squareLine_colours : ∀ l : List α, (∀ x ∈ l, P x = C.endProj (c x)) →
    ∃ h : l.map (fun x => C.lineEnd (c x)) = (l.map c).map C.lineEnd,
      (squareLine (fun x => C.lineEnd (c x)) P l).eval id (fun _ _ g => g) =
        eqToHom (congrArg (endsObject id) h) ≫ endsProj C.proj (l.map c) ≫
          eqToHom (congrArg (endsObject id) h.symm)
  | [], _ => ⟨rfl, by simp [squareLine]; rfl⟩
  | x :: l, hP => by
    obtain ⟨h, ih⟩ := eval_squareLine_colours l fun y hy => hP y (List.mem_cons_of_mem _ hy)
    refine ⟨congrArg (C.lineEnd (c x) :: ·) h, (eval_squareLine_cons _ P x l).trans ?_⟩
    rw [ih, hP x List.mem_cons_self]
    have key : ∀ {A X Y : V} (p : A ⟶ A) (e : X = Y) (q : Y ⟶ Y),
        p ⊗ₘ (eqToHom e ≫ q ≫ eqToHom e.symm) =
          eqToHom (congrArg (A ⊗ ·) e) ≫ (p ⊗ₘ q) ≫ eqToHom (congrArg (A ⊗ ·) e.symm) := by
      rintro A X _ p rfl q
      simp
    refine (key _ (congrArg (endsObject id) h) _).trans ?_
    have hcons : ∀ (b : C.Colour × Bool) (l : List (C.Colour × Bool)),
        C.endProj b ⊗ₘ endsProj C.proj l = endsProj C.proj (b :: l) := by
      rintro ⟨b, _ | _⟩ l <;> rfl
    rw [hcons]
    rfl

/-- Squares with identities on a line do nothing. -/
theorem eval_squareLine_id : ∀ l : List α, (∀ x ∈ l, P x = 𝟙 _) →
    (squareLine (fun x => C.lineEnd (c x)) P l).eval id (fun _ _ g => g) = 𝟙 _
  | [], _ => SlicedTangle.eval_id _ _ _
  | x :: l, hP => by
    refine (eval_squareLine_cons _ P x l).trans ?_
    rw [eval_squareLine_id l fun y hy => hP y (List.mem_cons_of_mem _ hy), hP x List.mem_cons_self]
    exact id_tensorHom_id _ _

end SkeinColours

namespace GraphModel.SpanningFrame

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {oN : ManifoldOrientation (𝓡 3) N} {Γ : GraphModel oN}
  (F : Γ.SpanningFrame) {col : Γ.Edge → V}

/-- A state in the cube across an edge: the turn and the squares on its two ends. -/
def midPicture (e : Γ.Edge) (L : F.StateLabels col (CouponColour V)) :
    SpacePicture V (CouponColour V) :=
  (stepPicture ((F.stateMidShape e).strand (l := [F.tip col (e, true)])
      (r := [F.tip col (e, false)])
      F.unit_pos (F.tip col (e, true)) (F.tip col (e, false)))
    ((F.stateMidShape e).square (l := [F.tip col (e, true)]) (r := [F.tip col (e, false)])
      (L.turn e) (L.onEnd (e, true)) (L.onEnd (e, false)))).restrict {z | z 1 ∈ Icc (-1 : ℝ) 1}

/-- A state in the cube of a vertex: the squares on the ends there and the coupon over them. -/
def starPicture (v : Γ.Vertex) (L : F.StateLabels col (CouponColour V)) :
    SpacePicture V (CouponColour V) :=
  (stepPicture (((F.legShape v).reindex (List.length_map _)).strand (s := F.line col v) F.unit_pos)
    (((F.legShape v).reindex (List.length_map _)).square
      (fun i => (F.stateSquare L (.inr (.inl ⟨v, i.cast (List.length_map _)⟩))).label)
      (L.atVertex v))).restrict {z | z 1 ∈ Icc (-1 : ℝ) 1}

variable (L : F.StateLabels col (CouponColour V))

omit [BraidedCategory V] [RibbonCategory V] [Preadditive V] in
/-- The part outside the cube across an edge forgets the turn and the squares in it. -/
theorem restrict_stateGraph_mid_compl (e : Γ.Edge) {L' : F.StateLabels col (CouponColour V)}
    (ht : ∀ e' ≠ e, L.turn e' = L'.turn e') (hg : ∀ h, h.1 ≠ e → L.onEnd h = L'.onEnd h)
    (hv : ∀ v, L.atVertex v = L'.atVertex v) :
    (RibbonPicture.ofGraph (F.stateGraph L).1).restrict (F.mid e '' closedBox)ᶜ =
      (RibbonPicture.ofGraph (F.stateGraph L').1).restrict (F.mid e '' closedBox)ᶜ := by
  refine F.restrict_stateGraph_compl_eq L fun c => ?_
  rcases c with e' | ⟨v, i⟩ | v
  · by_cases he : e' = e
    · subst he
      refine .inr fun p => mem_image_of_mem _ fun j => ?_
      obtain ⟨h2, h0, h1⟩ := F.square_spec L (.inl e') p.2
      fin_cases j <;> simp [abs_le]
      · exact abs_le.1 (h0.trans (by norm_num))
      · exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
      · simp [h2]
    · exact .inl (by simp [stateSquare, centredSquare, ht e' he])
  · by_cases he : ((F.ends v).get i).1 = e
    · refine .inr fun p => ?_
      obtain ⟨h2, h0, h1⟩ := F.square_spec L (.inr (.inl ⟨v, i⟩)) p.2
      set g := (F.ends v).get i with hg'
      have hb := F.band_bounds g
      set z := (F.stateSquare L (.inr (.inl ⟨v, i⟩))).map p with hz
      refine ⟨z + !₂[F.top g - F.exit g, 2 - F.band, 0], fun j => ?_, ?_⟩
      · have ht' := abs_lt.1 (show |F.top g| < 1 / 2 by linarith [F.top_mem g, F.size_pos])
        fin_cases j <;> simp [abs_le]
        · constructor <;> linarith [abs_le.1 h0, ht'.1, ht'.2, F.size_le, F.size_pos]
        · constructor <;> linarith [h1.1, h1.2, F.band_lt_size, F.size_le, F.layer_pos,
            F.bandHeight_pos]
        · simp [h2]
      · show F.mid e _ = F.star v z
        have hgv : Γ.endPoint g = v := F.endPoint_get v i
        rw [← he, ← F.star_eq_mid g (z := z) (by linarith [F.size_pos])
          ⟨by linarith [h1.1, F.band_lt_size], by linarith [h1.2, F.band_lt_size, F.layer_pos]⟩
          (by rw [h2, abs_zero]; exact F.size_pos.le), hgv]
    · exact .inl (by simp only [stateSquare, centredSquare]; rw [hg _ he])
  · exact .inl (by simp [stateSquare, centredSquare, hv v])

omit [BraidedCategory V] [RibbonCategory V] [Preadditive V] in
/-- The part outside the cube of a vertex forgets the squares and the coupon in it. -/
theorem restrict_stateGraph_star_compl (v : Γ.Vertex) {L' : F.StateLabels col (CouponColour V)}
    (ht : ∀ e, L.turn e = L'.turn e) (hg : ∀ h, Γ.endPoint h ≠ v → L.onEnd h = L'.onEnd h)
    (hv : ∀ w ≠ v, L.atVertex w = L'.atVertex w) :
    (RibbonPicture.ofGraph (F.stateGraph L).1).restrict (F.star v '' closedBox)ᶜ =
      (RibbonPicture.ofGraph (F.stateGraph L').1).restrict (F.star v '' closedBox)ᶜ := by
  refine F.restrict_stateGraph_compl_eq L fun c => ?_
  rcases c with e | ⟨w, i⟩ | w
  · exact .inl (by simp [stateSquare, centredSquare, ht e])
  · by_cases hw : w = v
    · subst hw
      exact .inr fun p => F.square_mem_star (L := L) (.inl ⟨w, i⟩) p.2
    · refine .inl ?_
      simp only [stateSquare, centredSquare]
      rw [hg _ (by rwa [F.endPoint_get w i])]
  · by_cases hw : w = v
    · subst hw
      exact .inr fun p => F.square_mem_star (L := L) (.inr w) p.2
    · exact .inl (by simp [stateSquare, centredSquare, hv w hw])

variable (C : SkeinColours V R) (a : Γ.Edge → C.Colour)

omit [BraidedCategory V] [RibbonCategory V] [Preadditive V] in
/-- A state in the cube across an edge draws a branching diagram. -/
theorem isDrawing_midPicture (e : Γ.Edge) (L : F.StateLabels col (CouponColour V)) :
    IsDrawing (F.midPicture e L)
      (branchDiagram (L.turn e) (L.onEnd (e, true)) (L.onEnd (e, false)) (F.midOrder e)) :=
  BranchShape.isDrawing_branchDiagram _ _ _ _ _ _ (F.midOrder_spec e _ _ _ _ _ _)

/-- A state through colours in the cube of a vertex draws a coupon over a line of squares. -/
theorem isDrawing_starPicture (v : Γ.Vertex)
    (g : ∀ h : Γ.Edge × Bool,
      endObject id (C.lineEnd (a h.1, h.2)) ⟶ endObject id (C.lineEnd (a h.1, h.2)))
    (f : ∀ v, C.lineObject (F.colourLine C a v) ⟶ 𝟙_ V) :
    IsDrawing (F.starPicture v (F.colourLabels C a g f))
      ((squareLine (F.tip fun e => C.obj (a e)) g (F.ends v)).comp
        (couponDiagram ((F.colourLabels C a g f).atVertex v))) := by
  obtain ⟨hlen, hs⟩ := slices_squareLine (F.tip fun e => C.obj (a e)) g (F.ends v)
  exact LegShape.isDrawing _ F.unit_pos
    (squareLine (F.tip fun e => C.obj (a e)) g (F.ends v)).isPath
    (hlen.trans (List.length_map _).symm) _
    (fun i => ⟨_, _, by simp, rfl, hs i (i.2.trans_eq (List.length_map _))⟩) _ _ rfl

omit [BraidedCategory V] [RibbonCategory V] [Preadditive V] in
/-- The graph of a state shows the pictures in the cubes across the edges. -/
theorem graphAgreesWith_midPicture (L : F.StateLabels col (CouponColour V)) (e : Γ.Edge) :
    GraphAgreesWith (F.mid e)
      ((RibbonPicture.ofGraph (F.stateGraph L).1).restrict (F.mid e '' closedBox)ᶜ)
      (F.midPicture e L) (F.stateGraph L) :=
  graphAgreesWith_of_restrict (F.isDrawing_midPicture e L)
    (F.restrict_stateGraph_mid L e)

/-- The graph of a state through colours shows the pictures in the cubes of the vertices. -/
theorem graphAgreesWith_starPicture (v : Γ.Vertex)
    (g : ∀ h : Γ.Edge × Bool,
      endObject id (C.lineEnd (a h.1, h.2)) ⟶ endObject id (C.lineEnd (a h.1, h.2)))
    (f : ∀ v, C.lineObject (F.colourLine C a v) ⟶ 𝟙_ V) :
    GraphAgreesWith (F.star v)
      ((RibbonPicture.ofGraph (F.colourState C a g f).1).restrict (F.star v '' closedBox)ᶜ)
      (F.starPicture v (F.colourLabels C a g f)) (F.colourState C a g f) :=
  graphAgreesWith_of_restrict (F.isDrawing_starPicture C a v g f)
    (F.restrict_stateGraph_star (F.colourLabels C a g f) v)

/-- Every state through colours with identities on the ends is a combination of those with members
of families at the vertices that span the invariants up to scalars. -/
theorem classIn_colourState_mem_span [MonoidalPreadditive V] [MonoidalLinear R V] [IsDomain R]
    (hRK : Injective (algebraMap R K))
    {n : Γ.Vertex → ℕ} (ψ : ∀ v, Fin (n v) → (C.lineObject (F.colourLine C a v) ⟶ 𝟙_ V))
    (hψ : ∀ v, ∀ g ∈ C.invariants (F.colourLine C a v),
      ∃ r : R, r ≠ 0 ∧ r • g ∈ Submodule.span R (range (ψ v)))
    (f : ∀ v, C.lineObject (F.colourLine C a v) ⟶ 𝟙_ V) :
    classIn oN R K Γ.regionOpens (F.colourState C a (fun _ => 𝟙 _) f)
        (F.image_stateGraph_subset _) ∈
      Submodule.span K ((fun f' => classIn oN R K Γ.regionOpens
        (F.colourState C a (fun _ => 𝟙 _) f') (F.image_stateGraph_subset _)) ''
          {f' | ∀ v, f' v ∈ range (ψ v)}) := by
  classical
  let col' : Γ.Edge → V := fun e => C.obj (a e)
  let X : (∀ h : Γ.Edge × Bool,
      endObject id (C.lineEnd (a h.1, h.2)) ⟶ endObject id (C.lineEnd (a h.1, h.2))) →
      (∀ v, C.lineObject (F.colourLine C a v) ⟶ 𝟙_ V) → _ := fun g f =>
    classIn oN R K Γ.regionOpens (F.colourState C a g f) (F.image_stateGraph_subset _)
  -- the colours on the squares of one edge after another
  let G : Finset Γ.Edge → ∀ h : Γ.Edge × Bool,
      endObject id (C.lineEnd (a h.1, h.2)) ⟶ endObject id (C.lineEnd (a h.1, h.2)) := fun S h =>
    if h.1 ∈ S then C.endProj (a h.1, h.2) else 𝟙 _
  have step₁ : ∀ S, ∃ r : K, r ≠ 0 ∧ X (G S) f = r • X (G ∅) f := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨1, one_ne_zero, (one_smul K _).symm⟩
    | @insert e S he ih =>
      obtain ⟨r₀, hr₀, ih⟩ := ih
      obtain ⟨r, hr, habs⟩ := C.exists_absorb_relation (a e)
      have hK := fun L => F.graphAgreesWith_midPicture (col := col') L e
      have hKeq := F.restrict_stateGraph_mid_compl (F.colourLabels C a (G S) f) e
        (L' := F.colourLabels C a (G (insert e S)) f) (fun _ _ => rfl)
        (fun h hh => by simp [colourLabels, G, hh]) fun _ => rfl
      have h₁ : ∀ b, G (insert e S) (e, b) = C.endProj (a e, b) := fun b => by simp [G]
      have h₂ : ∀ b, G S (e, b) = 𝟙 _ := fun b => by simp [G, he]
      have hrel := smul_classIn_eq_sum (K := K) (F.isPositiveEmbedding_mid e) (F.mid_mem_region e)
        (F.image_stateGraph_subset (F.colourLabels C a (G (insert e S)) f))
        (T := fun _ : Fin 1 => F.colourState C a (G S) f) (fun _ => F.image_stateGraph_subset _)
        (F.isDrawing_midPicture e _) (hK _)
        (fun _ => ⟨F.isDrawing_midPicture e _, hKeq ▸ hK _⟩) 1 (fun _ => r) ?_
      · refine ⟨algebraMap R K r * r₀, mul_ne_zero ((map_ne_zero_iff _ hRK).2 hr) hr₀, ?_⟩
        rw [map_one, one_smul, Fin.sum_univ_one] at hrel
        rw [mul_smul, ← ih]
        exact hrel
      · rw [Fin.sum_univ_one, one_smul]
        show (branchDiagram (C.bendUp (a e)) (endColour _ (G (insert e S) (e, true)))
            (endColour _ (G (insert e S) (e, false))) (F.midOrder e)).eval id (fun _ _ g => g) =
          r • (branchDiagram (C.bendUp (a e)) (endColour _ (G S (e, true)))
            (endColour _ (G S (e, false))) (F.midOrder e)).eval id (fun _ _ g => g)
        rw [h₁, h₁, h₂, h₂]
        exact (habs _).trans (congrArg (r • ·) (eval_branchDiagram_id _ _).symm)
  -- the coupons of one vertex after another
  let P : Finset Γ.Vertex → ∀ h : Γ.Edge × Bool,
      endObject id (C.lineEnd (a h.1, h.2)) ⟶ endObject id (C.lineEnd (a h.1, h.2)) := fun S h =>
    if Γ.endPoint h ∈ S then C.endProj (a h.1, h.2) else 𝟙 _
  have step₂ : ∀ S, ∀ f : ∀ v, C.lineObject (F.colourLine C a v) ⟶ 𝟙_ V,
      (∀ v ∉ S, f v ∈ range (ψ v)) → X (P S) f ∈ Submodule.span K
        ((fun f' => X (fun _ => 𝟙 _) f') '' {f' | ∀ v, f' v ∈ range (ψ v)}) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro f hf
      rw [show P ∅ = fun _ => 𝟙 _ from funext fun h => by simp [P]]
      exact Submodule.subset_span ⟨f, fun v => hf v (Finset.notMem_empty v), rfl⟩
    | @insert v S hv ih =>
      intro f hf
      have hK := F.graphAgreesWith_starPicture C a v
      obtain ⟨r, hr, hrg⟩ := hψ v _ (C.endsProj_comp_mem (F.colourLine C a v) (f v))
      obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hrg
      have hKeq := fun j => F.restrict_stateGraph_star_compl
        (F.colourLabels C a (P S) (update f v (ψ v j))) v
        (L' := F.colourLabels C a (P (insert v S)) f) (fun _ => rfl)
        (fun h hh => by simp [colourLabels, P, hh])
        (fun w hw => by simp [colourLabels, update_of_ne hw]; rfl)
      have hin : ∀ h ∈ F.ends v, Γ.endPoint h = v := fun h hh => ((F.ends_spec v).2 h).1 hh
      obtain ⟨hline, hP⟩ := C.eval_squareLine_colours
        (fun h : Γ.Edge × Bool => (a h.1, h.2)) (P (insert v S)) (F.ends v)
        fun h hh => by simp [P, hin h hh]
      have hI := C.eval_squareLine_id (fun h : Γ.Edge × Bool => (a h.1, h.2)) (P S) (F.ends v)
        fun h hh => by simp [P, hin h hh, hv]
      have hrel := smul_classIn_eq_sum (K := K) (F.isPositiveEmbedding_star v) (F.star_mem_region v)
        (F.image_stateGraph_subset (F.colourLabels C a (P (insert v S)) f))
        (T := fun j => F.colourState C a (P S) (update f v (ψ v j)))
        (fun _ => F.image_stateGraph_subset _) (F.isDrawing_starPicture C a v _ f) (hK _ _)
        (fun j => ⟨F.isDrawing_starPicture C a v _ _, hKeq j ▸ hK _ _⟩) r b ?_
      · have hr' : algebraMap R K r ≠ 0 := (map_ne_zero_iff _ hRK).2 hr
        refine (Submodule.smul_mem_iff _ hr').1 (hrel ▸ Submodule.sum_mem _ fun j _ =>
          Submodule.smul_mem _ _ (ih _ fun w hw => ?_))
        rcases eq_or_ne w v with rfl | hne
        · exact ⟨j, by simp⟩
        · rw [update_of_ne hne]
          exact hf w (by simp [hne, hw])
      · have key : ∀ (g : ∀ h : Γ.Edge × Bool,
            endObject id (C.lineEnd (a h.1, h.2)) ⟶ endObject id (C.lineEnd (a h.1, h.2)))
            (f' : ∀ v, C.lineObject (F.colourLine C a v) ⟶ 𝟙_ V),
            ((squareLine (F.tip col') g (F.ends v)).comp
              (couponDiagram ((F.colourLabels C a g f').atVertex v))).eval id (fun _ _ g => g) =
            (squareLine (F.tip col') g (F.ends v)).eval id (fun _ _ g => g) ≫
              eqToHom (congrArg (endsObject id) hline) ≫ f' v := fun g f' =>
          (SlicedTangle.eval_comp id _ _ _).trans
              (congrArg (fun z => CategoryStruct.comp _ z) (eval_couponDiagram _))
        refine (congrArg (r • ·) ((key (P (insert v S)) f).trans
          (congrArg (fun z => CategoryStruct.comp z _) hP))).trans (Eq.trans ?_
          (Finset.sum_congr rfl fun j _ => congrArg (b j • ·)
            ((key (P S) _).trans (congrArg (fun z => CategoryStruct.comp z _) hI))).symm)
        simp only [Category.assoc, update_self, eqToHom_trans_assoc, eqToHom_refl,
          Category.id_comp]
        have fin : ∀ {A B T : V} (e : A ⟶ B) (u : B ⟶ T) (w : Fin (n v) → (B ⟶ T)),
            (∑ j, b j • w j) = r • u → r • (e ≫ u) = ∑ j, b j • (𝟙 A ≫ e ≫ w j) := by
          intro A B T e u w h
          rw [← Linear.comp_smul, ← h, Preadditive.comp_sum]
          simp
        exact fin _ _ _ hb
  -- together
  obtain ⟨r, hr, h₁⟩ := step₁ Finset.univ
  have hG : G Finset.univ = P Finset.univ := funext fun h => by simp [G, P]
  have hG' : G ∅ = fun _ => 𝟙 _ := funext fun h => by simp [G]
  have h₂ := step₂ Finset.univ f fun v hv => absurd (Finset.mem_univ v) hv
  rw [← hG, h₁, hG'] at h₂
  exact (Submodule.smul_mem_iff _ hr).1 h₂

end GraphModel.SpanningFrame

end Canon.Skein

end
