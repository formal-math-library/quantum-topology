import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.RowRealisation

/-!
# Classes of diagrams between rows exist

A tangle in the cube that agrees near the two faces with a diagram between rows is, seen in the
thickened plane, such a diagram, and motions of tangles relative to their free ends are isotopies
of these diagrams. So a diagram between rows, moved into the square and then to a drawing, has a
class.

## Main results

* `Canon.Skein.RibbonLevel.exists_isClassOf`: every diagram between rows has a class.
-/

noncomputable section

open CategoryTheory Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein.RibbonLevel

universe u v

open RibbonGraphCategory (cubePoint IsRow rowEnds IsClassOf)
open RibbonTangle (Space Tangle Motion RelIsotopic IsFreeEnd endStrips endStrips_mono
  restrict_eq_of_subset levelSet)
open SlabDiagram (slabPoint contMDiff_slabPoint injective_mfderiv_slabPoint)

section Motion

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {G G' S : Tangle κ Coupon}

/-- The part of a motion up to a time, its time rescaled. -/
lemma nonempty_motion_upTo (m : Motion G G') {s : ℝ} (hn : S.numEnds = G.numEnds)
    (h : S.HasPieces G (fun i t => m.loop i (s, t)) (fun i t => m.edge i (s, t))
      fun c p => m.coupon c (s, p)) :
    Nonempty (Motion G S) := by
  have hsc : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1 * s, p.2) := by fun_prop
  have hsc' : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) => (p.1 * s, p.2) := by fun_prop
  exact ⟨{
    loop := fun i p => m.loop i (p.1 * s, p.2)
    edge := fun i p => m.edge i (p.1 * s, p.2)
    coupon := fun c p => m.coupon c (p.1 * s, p.2)
    smooth_loop := fun i => (m.smooth_loop i).comp hsc.contMDiff
    smooth_edge := fun i => (m.smooth_edge i).comp hsc.contMDiff.contMDiffOn
      fun p hp => ⟨mem_univ _, hp.2⟩
    smooth_coupon := fun c => (m.smooth_coupon c).comp hsc'.contMDiff
    exists_tangle := fun u => m.exists_tangle (u * s)
    loop_zero := fun i t => by simpa using m.loop_zero i t
    edge_zero := fun i t ht => by simpa using m.edge_zero i t ht
    coupon_zero := fun c p hp => by simpa using m.coupon_zero c p hp
    numEnds_eq := hn
    hasPieces_one := by simpa using h
    loop_mem := fun i u t => m.loop_mem i _ t
    edge_mem := fun i u t ht => m.edge_mem i _ t ht
    coupon_mem := fun c u p hp => m.coupon_mem c _ p hp
    fixed_ends := by
      obtain ⟨η, hη, hfix⟩ := m.fixed_ends
      exact ⟨η, hη, fun i b hb u t ht hlt => hfix i b hb _ t ht hlt⟩ }⟩

/-- The free ends of `S` lie on the two faces, and near them `S` shows what `P` shows. -/
def AgreesAtEnds (P : SpacePicture κ Coupon) (S : Tangle κ Coupon) : Prop :=
  (∀ i b, IsFreeEnd S i b → |(S.edge i ((b : ℕ) : ℝ)).proj 1| = 1) ∧
    ∃ ε > (0 : ℝ), (RibbonPicture.ofGraph S).restrict (endStrips ε) = P.restrict (endStrips ε)

/-- A motion keeps what a tangle shows at the two faces. -/
lemma AgreesAtEnds.of_motion {P : SpacePicture κ Coupon} (h : AgreesAtEnds P G)
    (m : Motion G G') : AgreesAtEnds P G' := by
  obtain ⟨hfree, ε, hε, he⟩ := h
  refine ⟨fun j b hb => ?_, ?_⟩
  · obtain ⟨eL, eE, eC, -, -, -, -, hedge, -, hiff⟩ := m.exists_equiv_one
    obtain ⟨η, hη, hfix⟩ := m.fixed_ends
    obtain ⟨i, rfl⟩ := eE.surjective j
    rw [hedge i _ (arcEnd_mem_Icc b),
      hfix i b ((hiff i b).1 hb) 1 _ (arcEnd_mem_Icc b) (by simpa using hη)]
    exact hfree i b ((hiff i b).1 hb)
  · obtain ⟨δ, hδe, hδ⟩ := (m.eventually_restrict_eq.and self_mem_nhdsWithin).exists
    exact ⟨min ε δ, lt_min hε hδ,
      (restrict_eq_of_subset (endStrips_mono (min_le_right ε δ)) hδe).trans
        (restrict_eq_of_subset (endStrips_mono (min_le_left ε δ)) he)⟩

end Motion

section Diagram

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {X Y : SkeinObject V (𝓡 2) Plane}

/-- Going to the cube and back changes no picture. -/
lemma picture_map_slabPoint (P : RibbonPicture V (CouponColour V) ((𝓡 2).prod 𝓘(ℝ)) (Plane × ℝ)) :
    ((P.map cubePoint : SpacePicture V (CouponColour V)).map slabPoint :
      RibbonPicture V (CouponColour V) ((𝓡 2).prod 𝓘(ℝ)) (Plane × ℝ)) = P := by
  rw [RibbonPicture.map_map P (contMDiff_cubePoint.mdifferentiable (by simp))
    (contMDiff_slabPoint.mdifferentiable (by simp)),
    show slabPoint ∘ cubePoint = id from funext slabPoint_cubePoint]
  simp [RibbonPicture.map, RibbonPicture.ribbons, RibbonPicture.coupons, tangentMap_id]

/-- Going to the thickened plane and back changes no picture. -/
lemma picture_map_cubePoint (P : SpacePicture V (CouponColour V)) :
    ((P.map slabPoint :
      RibbonPicture V (CouponColour V) ((𝓡 2).prod 𝓘(ℝ)) (Plane × ℝ)).map cubePoint :
        SpacePicture V (CouponColour V)) = P := by
  rw [RibbonPicture.map_map P (contMDiff_slabPoint.mdifferentiable (by simp))
    (contMDiff_cubePoint.mdifferentiable (by simp)),
    show cubePoint ∘ slabPoint = id from funext cubePoint_slabPoint]
  simp [RibbonPicture.map, RibbonPicture.ribbons, RibbonPicture.coupons, tangentMap_id]

/-- The part of a column in two collars. -/
lemma column_restrict (Z : SkeinObject V (𝓡 2) Plane) {J : Set ℝ} {η : ℝ} :
    (Z.column (CouponColour V) J).restrict {z : Plane × ℝ | z.2 ∉ Ioo η (1 - η)} =
      Z.column (CouponColour V) (J \ Ioo η (1 - η)) := by
  refine Prod.ext (Set.ext fun d => ⟨?_, ?_⟩) (Set.ext fun c => ⟨fun hc => hc.1, fun hc => hc.elim⟩)
  · rintro ⟨⟨i, h, hJ, r, hr, rfl⟩, hd⟩
    exact ⟨i, h, ⟨hJ, hd⟩, r, hr, rfl⟩
  · rintro ⟨i, h, ⟨hJ, hd⟩, r, hr, rfl⟩
    exact ⟨⟨i, h, hJ, r, hr, rfl⟩, hd⟩

/-- The diagram of a tangle that agrees near the faces with a diagram. -/
def toDiagram (T₀ : SkeinDiagram X Y) (S : Tangle V (CouponColour V))
    (h : AgreesAtEnds (T₀.picture.map cubePoint) S) : SkeinDiagram X Y where
  graph := S.map contMDiff_slabPoint (LeftInverse.injective cubePoint_slabPoint)
    injective_mfderiv_slabPoint
  free_end i b e he := by
    rcases eq_or_eq_neg_of_abs_eq (h.1 i b ⟨e, he⟩) with hv | hv
    · right
      show ((S.edge i ((b : ℕ) : ℝ)).proj 1 + 1) / 2 = 1
      rw [hv]
      norm_num
    · left
      show ((S.edge i ((b : ℕ) : ℝ)).proj 1 + 1) / 2 = 0
      rw [hv]
      norm_num
  collar := by
    obtain ⟨η₀, h0, h1, hcol⟩ := T₀.collar
    obtain ⟨-, ε, hε, he⟩ := h
    set η := min η₀ (ε / 4)
    have hη : 0 < η := lt_min h0 (by linarith)
    have hle : η ≤ η₀ := min_le_left _ _
    refine ⟨η, hη, hle.trans_lt h1, ?_⟩
    have hU : slabPoint ⁻¹' {z : Plane × ℝ | z.2 ∉ Ioo η (1 - η)} ⊆ endStrips ε := by
      intro z hz
      have hε' : η ≤ ε / 4 := min_le_right _ _
      show 1 - ε < |z 1|
      by_contra hlt
      have := abs_le.1 (not_lt.1 hlt)
      exact hz ⟨show η < (z 1 + 1) / 2 by linarith, show (z 1 + 1) / 2 < 1 - η by linarith⟩
    have hsub : {z : Plane × ℝ | z.2 ∉ Ioo η (1 - η)} ⊆ {z | z.2 ∉ Ioo η₀ (1 - η₀)} :=
      fun z hz hm => hz ⟨hle.trans_lt hm.1, hm.2.trans_le (by linarith)⟩
    have key : ∀ P : RibbonPicture V (CouponColour V) ((𝓡 2).prod 𝓘(ℝ)) (Plane × ℝ),
        P.restrict {z : Plane × ℝ | z.2 ∉ Ioo η (1 - η)} =
          (P.restrict {z | z.2 ∉ Ioo η₀ (1 - η₀)}).restrict {z | z.2 ∉ Ioo η (1 - η)} := fun P =>
      Prod.ext (Set.ext fun _ => ⟨fun h => ⟨⟨h.1, hsub h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩)
        (Set.ext fun _ => ⟨fun ⟨hc, p, hp⟩ => ⟨⟨hc, p, hsub hp⟩, p, hp⟩, fun h => ⟨h.1.1, h.2⟩⟩)
    rw [EmbeddedRibbonGraph.ofGraph_map, RibbonPicture.restrict_map,
      restrict_eq_of_subset hU he, ← RibbonPicture.restrict_map, picture_map_slabPoint, key,
      SkeinDiagram.picture, hcol]
    have hdist : ∀ (P Q : RibbonPicture V (CouponColour V) ((𝓡 2).prod 𝓘(ℝ)) (Plane × ℝ))
        (U : Set (Plane × ℝ)), (P.union Q).restrict U = (P.restrict U).union (Q.restrict U) :=
      fun P Q U => Prod.ext (Set.ext fun _ => or_and_right) (Set.ext fun _ => or_and_right)
    rw [hdist, column_restrict, column_restrict,
      show Icc 0 η₀ \ Ioo η (1 - η) = Icc 0 η from Set.ext fun a => ?_,
      show Icc (1 - η₀) 1 \ Ioo η (1 - η) = Icc (1 - η) 1 from Set.ext fun a => ?_]
    · simp only [Set.mem_sdiff, mem_Icc, mem_Ioo]
      constructor
      · rintro ⟨⟨a0, a1⟩, ha⟩
        exact ⟨not_lt.1 fun hlt => ha ⟨by linarith, hlt⟩, a1⟩
      · rintro ⟨a0, a1⟩
        exact ⟨⟨by linarith, a1⟩, fun hm => by linarith [hm.2]⟩
    · simp only [Set.mem_sdiff, mem_Icc, mem_Ioo]
      constructor
      · rintro ⟨⟨a0, a1⟩, ha⟩
        exact ⟨a0, not_lt.1 fun hlt => ha ⟨hlt, by linarith⟩⟩
      · rintro ⟨a0, a1⟩
        exact ⟨⟨a0, a1.trans hle⟩, fun hm => by linarith [hm.1]⟩

variable {T₀ : SkeinDiagram X Y} {G G' : Tangle V (CouponColour V)}

/-- A motion of tangles is an isotopy of the diagrams. -/
lemma isIsotopic_toDiagram (m : Motion G G') (h : AgreesAtEnds (T₀.picture.map cubePoint) G) :
    (toDiagram T₀ G h).IsIsotopic (toDiagram T₀ G' (h.of_motion m)) := by
  have hT := contMDiff_slabPoint.contMDiff_tangentMap (m := ∞) (by simp)
  refine .rel _ _ ⟨fun i p => tangentMap (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) slabPoint (m.loop i p),
    fun i p => tangentMap (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) slabPoint (m.edge i p),
    fun c p => slabPoint (m.coupon c p), fun i => hT.comp (m.smooth_loop i),
    fun i => hT.comp_contMDiffOn (m.smooth_edge i),
    fun c => contMDiff_slabPoint.comp (m.smooth_coupon c), fun s => ?_,
    fun i t => congrArg _ (m.loop_zero i t), fun i t ht => congrArg _ (m.edge_zero i t ht),
    fun c p hp => congrArg slabPoint (m.coupon_zero c p hp), ?_⟩
  · obtain ⟨S, hn, hS⟩ := m.exists_tangle s
    obtain ⟨m'⟩ := nonempty_motion_upTo m hn hS
    exact ⟨toDiagram T₀ S (h.of_motion m'), hS.map contMDiff_slabPoint
      (LeftInverse.injective cubePoint_slabPoint) injective_mfderiv_slabPoint⟩
  · exact m.hasPieces_one.map contMDiff_slabPoint (LeftInverse.injective cubePoint_slabPoint)
      injective_mfderiv_slabPoint

/-- Tangles isotopic relative to their free ends give isotopic diagrams. -/
lemma exists_isIsotopic_of_relIsotopic (hr : RelIsotopic G G') :
    (AgreesAtEnds (T₀.picture.map cubePoint) G ↔ AgreesAtEnds (T₀.picture.map cubePoint) G') ∧
      ∀ (h : AgreesAtEnds (T₀.picture.map cubePoint) G)
        (h' : AgreesAtEnds (T₀.picture.map cubePoint) G'),
        (toDiagram T₀ G h).IsIsotopic (toDiagram T₀ G' h') := by
  induction hr with
  | rel A B hAB =>
    obtain ⟨m⟩ := hAB
    exact ⟨⟨fun h => h.of_motion m, fun h => h.of_motion m.nonempty_symm.some⟩,
      fun h _ => isIsotopic_toDiagram m h⟩
  | refl A => exact ⟨Iff.rfl, fun _ _ => Relation.EqvGen.refl _⟩
  | symm A B _ ih => exact ⟨ih.1.symm, fun h h' => Relation.EqvGen.symm _ _ (ih.2 h' h)⟩
  | trans A B C _ _ ih ih' =>
    exact ⟨ih.1.trans ih'.1, fun h h' =>
      Relation.EqvGen.trans _ _ _ (ih.2 h (ih.1.1 h)) (ih'.2 (ih.1.1 h) h')⟩

/-- A diagram is isotopic to the diagram of its tangle in the cube. -/
lemma isIsotopic_toDiagram_cubeTangle (T : SkeinDiagram X Y)
    (h : AgreesAtEnds (T.picture.map cubePoint) (cubeTangle T)) :
    T.IsIsotopic (toDiagram T (cubeTangle T) h) := by
  have hb : ∀ b : TangentBundle ((𝓡 2).prod 𝓘(ℝ)) (Plane × ℝ),
      tangentMap (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) slabPoint
        (tangentMap ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) cubePoint b) = b := fun b => by
    rw [← comp_apply (f := tangentMap (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) slabPoint),
      ← tangentMap_comp (contMDiff_slabPoint.mdifferentiable (by simp))
        (contMDiff_cubePoint.mdifferentiable (by simp)),
      show slabPoint ∘ cubePoint = id from funext slabPoint_cubePoint, tangentMap_id]
    rfl
  exact SkeinDiagram.isIsotopic_of_hasPieces ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun i t => hb _, fun i t _ => hb _,
    fun c p _ => slabPoint_cubePoint _⟩

/-- Every diagram between rows has a class. -/
theorem exists_isClassOf (hX : IsRow X) (hY : IsRow Y) (T : SkeinDiagram X Y) :
    ∃ c, IsClassOf c T := by
  obtain ⟨T₁, h₁, hsq⟩ := exists_isIsotopic_inSquare hX hY T
  obtain ⟨δ, hδ⟩ := exists_isBoxed_cubeTangle hX hY T₁ hsq
  obtain ⟨G', δ', s, t, d, hrel, -, hd, hs, ht⟩ := hδ.exists_drawing
  have hG : AgreesAtEnds (T₁.picture.map cubePoint) (cubeTangle T₁) :=
    ⟨fun i b hb => (hδ.free_mem i b hb).2.1, 1, one_pos, by rw [ofGraph_cubeTangle]⟩
  obtain ⟨hiff, hiso⟩ := exists_isIsotopic_of_relIsotopic (T₀ := T₁) hrel
  set T' := toDiagram T₁ G' (hiff.1 hG)
  have hpic : T'.picture.map cubePoint = RibbonPicture.ofGraph G' :=
    (congrArg (fun P => RibbonPicture.map cubePoint P)
      (G'.ofGraph_map contMDiff_slabPoint (LeftInverse.injective cubePoint_slabPoint)
        injective_mfderiv_slabPoint)).trans (picture_map_cubePoint _)
  obtain ⟨hX', hY'⟩ := hasEnds_cubeTangle hX hY T'
  simp only [levelSet, ofGraph_cubeTangle, hpic] at hX' hY'
  obtain rfl := hs.unique hX'
  obtain rfl := ht.unique hY'
  exact ⟨SlicedTangle.DiagramCategory.homMk d, T', d,
    .trans _ _ _ h₁ (.trans _ _ _ (isIsotopic_toDiagram_cubeTangle T₁ hG) (hiso hG _)),
    hpic ▸ hd, rfl⟩

end Diagram

end Canon.Skein.RibbonLevel
