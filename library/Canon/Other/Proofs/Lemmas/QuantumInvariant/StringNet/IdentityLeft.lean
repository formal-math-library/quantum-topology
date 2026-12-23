import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.IdentityRight

/-!
# Straight strands stacked inside

In a graph with straight strands stacked inside it, each junction and the vertex of its strand
are a chain on a ray; contracting the chains and drawing the legs back gives the graph.
-/

open CategoryTheory MonoidalCategory Set Function

noncomputable section

namespace Canon.StringNet

universe w v u

/-- The change of radius that puts the junctions and the vertices of the strands in the places of
a chain around `11/8`, fixing the radii from `7/4` on and `1`. -/
def innerMove (r : ℝ) : ℝ :=
  r - 5 / 24 * max 0 (min (r - 1) (1 / 3)) - 44 / 105 * max 0 (min (r - 4 / 3) (7 / 24)) +
    23 / 15 * max 0 (min (r - 13 / 8) (1 / 8))

theorem isRadiusChange_innerMove : IsRadiusChange innerMove := by
  refine ⟨by unfold innerMove; fun_prop, fun a b h => ?_, by norm_num [innerMove]⟩
  have hsum : ∀ r : ℝ, max 0 (min (r - 1) (1 / 3)) + max 0 (min (r - 4 / 3) (7 / 24)) =
      max 0 (min (r - 1) (5 / 8)) := fun r => by
    rcases le_total r (4 / 3) with hr | hr
    · rw [min_eq_left (by linarith : r - 1 ≤ 1 / 3),
        max_eq_left ((min_le_left _ _).trans (by linarith : r - 4 / 3 ≤ 0)), add_zero,
        min_eq_left (by linarith : r - 1 ≤ 5 / 8)]
    · rw [min_eq_right (by linarith : 1 / 3 ≤ r - 1), max_eq_right (by norm_num),
        max_eq_right (le_min (by linarith) (by norm_num)),
        max_eq_right (le_min (by linarith) (by norm_num)), ← min_add_add_left]
      norm_num
      ring_nf
  have hmono : ∀ c d : ℝ, max 0 (min (a - c) d) ≤ max 0 (min (b - c) d) := fun c d =>
    max_le_max le_rfl (min_le_min (by linarith) le_rfl)
  have hlip : max 0 (min (b - 1) (5 / 8 : ℝ)) - max 0 (min (a - 1) (5 / 8)) ≤ b - a := by
    rcases max_cases 0 (min (b - 1) (5 / 8 : ℝ)) with ⟨ht, ht'⟩ | ⟨ht, ht'⟩ <;>
      rcases max_cases 0 (min (a - 1) (5 / 8 : ℝ)) with ⟨hs, hs'⟩ | ⟨hs, hs'⟩ <;>
        rcases min_cases (a - 1) (5 / 8 : ℝ) with ⟨hs₁, hs₂⟩ | ⟨hs₁, hs₂⟩ <;>
          rcases min_cases (b - 1) (5 / 8 : ℝ) with ⟨ht₁, ht₂⟩ | ⟨ht₁, ht₂⟩ <;> linarith
  have k1 := hmono 1 (1 / 3)
  have k2 := hmono (4 / 3) (7 / 24)
  have k3 := hmono (13 / 8) (1 / 8)
  have ka := hsum a
  have kb := hsum b
  unfold innerMove
  linarith

theorem innerMove_eq {r : ℝ} (hr : 7 / 4 ≤ r) : innerMove r = r := by
  rw [innerMove, min_eq_right (by linarith), min_eq_right (by linarith),
    min_eq_right (by linarith)]
  norm_num
  ring

theorem innerMove_values :
    innerMove 1 = 1 ∧ innerMove (4 / 3) = 91 / 72 ∧ innerMove (13 / 8) = 172 / 120 ∧
      innerMove 2 = 2 := by
  refine ⟨?_, ?_, ?_, innerMove_eq (by norm_num)⟩ <;> norm_num [innerMove]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C]

omit [PivotalCategory C] in
theorem Stack.outerLeg_injective {V W : BoundaryValue Circle C}
    (F : ColouredGraph SurfaceOrientation.plane annulus (annulusValue V W)) :
    Injective (Stack.outerLeg F) := fun x y h => by
  simpa using (annulusEnd V W).symm.injective (Sum.inr_injective
    ((F.target_leg _).symm.trans ((congrArg F.target h).trans (F.target_leg _))))

variable {V W : BoundaryValue Circle C}
  (F : ColouredGraph SurfaceOrientation.plane annulus (annulusValue V W))

namespace IdentityLeft

/-- The stack with the strands moved into place. -/
abbrev moved : ColouredGraph SurfaceOrientation.plane annulus (annulusValue V W) :=
  (stackGraph (identityGraph V) F).mapRadial isRadiusChange_innerMove innerMove_values.1
    innerMove_values.2.2.2

theorem innerLeg_identity (x : Fin V.size) :
    Stack.innerLeg (identityGraph V) x = Strands.half V (x, false) := by
  refine ((identityGraph V).existsUnique_leg _).unique ((identityGraph V).target_leg _) ?_
  exact (Strands.target_half V (x, false)).trans rfl

theorem half_true_ne_innerLeg (x y : Fin V.size) :
    Strands.half V (x, true) ≠ Stack.innerLeg (identityGraph V) y := by
  rw [innerLeg_identity]
  simp

theorem outerLeg_spec (x : Fin V.size) :
    (stackData (identityGraph V) F).target
        (Stack.outerEdge (identityGraph V) F (Stack.outerLeg F x)) =
          .inl (Stack.junction (identityGraph V) F x) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (stackData (identityGraph V) F).edge
          (Stack.outerEdge (identityGraph V) F (Stack.outerLeg F x)) t =
        if t ≤ 1 / 2 then radialMap outerRadius (F.edge (Stack.outerLeg F x) (2 * t))
        else annulusPoint (V.point x) (1 / 8 + t / 4) := by
  rcases Stack.outer_cases (identityGraph V) F (Stack.outerLeg F x) with
    ⟨y, hy, -, ht, he⟩ | ⟨h, -, -⟩
  · obtain rfl := Stack.outerLeg_injective F hy
    exact ⟨ht, he⟩
  · exact absurd rfl (h x)

theorem mid_spec (x : Fin V.size) :
    (stackData (identityGraph V) F).target
        (Stack.innerEdge (identityGraph V) F (Strands.half V (x, false))) =
          .inl (Stack.junction (identityGraph V) F x) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (stackData (identityGraph V) F).edge
          (Stack.innerEdge (identityGraph V) F (Strands.half V (x, false))) t =
        ((min ((4 + t) / 3) (11 / 8 + t / 4) : ℝ) : ℂ) * V.point x := by
  rcases Stack.inner_cases (identityGraph V) F (Strands.half V (x, false)) with
    ⟨y, hy, -, ht, he⟩ | ⟨h, -, -⟩
  · rw [innerLeg_identity] at hy
    obtain rfl : x = y := congrArg Prod.fst ((Strands.half V).injective hy)
    refine ⟨ht, fun t ht' => ?_⟩
    rw [he t ht']
    split_ifs with h
    · erw [Strands.edge_half]
      simp only [cond_false]
      rw [radialMap_annulusPoint _ _ (by linarith [ht'.1]), annulusPoint_eq]
      congr 2
      rw [innerRadius, min_eq_right (by linarith [ht'.1]), min_eq_left (by linarith)]
      ring
    · rw [annulusPoint_eq]
      congr 2
      rw [min_eq_right (by linarith)]
      ring
  · exact absurd (innerLeg_identity x).symm (h x)

theorem last_spec (x : Fin V.size) :
    (stackData (identityGraph V) F).target
        (Stack.innerEdge (identityGraph V) F (Strands.half V (x, true))) =
          .inr ((annulusEnd V W).symm (.inl x)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (stackData (identityGraph V) F).edge
          (Stack.innerEdge (identityGraph V) F (Strands.half V (x, true))) t =
        (innerRadius (3 / 2 - t / 2) : ℂ) * V.point x := by
  rcases Stack.inner_cases (identityGraph V) F (Strands.half V (x, true)) with
    ⟨y, hy, -, -, -⟩ | ⟨-, hor, he⟩
  · exact absurd hy (half_true_ne_innerLeg x y)
  · refine ⟨?_, fun t ht' => ?_⟩
    · have htg : (identityGraph V).target (Strands.half V (x, true)) =
          .inr ((annulusEnd V V).symm (.inl x)) := Strands.target_half V _
      rcases hor with ⟨v, hv, -⟩ | ⟨y, hy, ht⟩
      · rw [htg] at hv; simp at hv
      · rw [htg] at hy
        obtain rfl : x = y := by
          simpa using (annulusEnd V V).symm.injective (Sum.inr_injective hy)
        exact ht
    · rw [he t ht']
      erw [Strands.edge_half]
      simp only [cond_true]
      rw [radialMap_annulusPoint _ _ (by linarith [ht'.2]), annulusPoint_eq]
      congr 2
      rw [sub_sub_cancel]
      congr 1
      ring

theorem innerVertex_middle (x : Fin V.size) :
    (stackData (identityGraph V) F).halfEdges
        (Stack.innerVertex (identityGraph V) F (Strands.middle V x)) =
      [(Stack.innerEdge _ F (Strands.half V (x, true)), true),
        (Stack.innerEdge _ F (Strands.half V (x, false)), true)] := by
  erw [Stack.halfEdges_inner, Strands.halfEdges_middle]
  rfl

theorem halfEdges_junction (x : Fin V.size) :
    (stackData (identityGraph V) F).halfEdges (Stack.junction (identityGraph V) F x) =
      [(Stack.innerEdge _ F (Strands.half V (x, false)), false),
        (Stack.outerEdge _ F (Stack.outerLeg F x), false)] := by
  rw [Stack.halfEdges_junction, innerLeg_identity]

/-- The chains of the moved stack: a leg, the outward half of its strand and the inward one. -/
def chains : Chains (moved F) (Fin V.size) where
  first x := Stack.outerEdge (identityGraph V) F (Stack.outerLeg F x)
  mid x := Stack.innerEdge (identityGraph V) F (Strands.half V (x, false))
  last x := Stack.innerEdge (identityGraph V) F (Strands.half V (x, true))
  near x := Stack.junction (identityGraph V) F x
  far x := Stack.innerVertex (identityGraph V) F (Strands.middle V x)
  bd x := (annulusEnd V W).symm (.inl x)
  target_first x := (outerLeg_spec F x).1
  target_mid x := (mid_spec F x).1
  source_mid x := (Stack.source_inner _ F _).trans
    (congrArg _ (Strands.source_half V (x, false)))
  source_last x := (Stack.source_inner _ F _).trans
    (congrArg _ (Strands.source_half V (x, true)))
  target_last x := (last_spec F x).1
  colour_eq x := by
    show (stackData (identityGraph V) F).colour _ = (stackData (identityGraph V) F).colour _
    rw [Stack.colour_outer, Stack.outerLeg, F.colour_leg, annulusValue_colour]
    erw [Stack.colour_inner]
    exact (Strands.colour_half V (x, true)).symm
  mem_near x a ha := by
    rcases List.mem_cons.1 ((halfEdges_junction F x) ▸ ha) with h | h
    exacts [.inr h, .inl (List.mem_singleton.1 h)]
  mem_far x a ha := by
    rcases List.mem_cons.1 ((innerVertex_middle F x) ▸ ha) with h | h
    exacts [.inr h, .inl (List.mem_singleton.1 h)]
  first_ne_mid x h := Sum.inl_ne_inr ((Stack.arc _ F).injective h).symm
  near_injective a b h := by simpa using (Stack.place _ F).injective h
  far_injective a b h := (Strands.middle V).injective
    (Sum.inl_injective (Sum.inl_injective ((Stack.place _ F).injective h)))

/-- The radius along a chain. -/
def radius₁ (s : ℝ) : ℝ := innerMove (15 / 8 - s / 4)

/-- The radius along the middle edge of a chain. -/
def radius₂ (s : ℝ) : ℝ := innerMove (min ((4 + s) / 3) (11 / 8 + s / 4))

/-- The radius along the last edge of a chain. -/
def radius₃ (s : ℝ) : ℝ := innerMove (innerRadius (3 / 2 - s / 2))

theorem continuous_radius : Continuous radius₁ ∧ Continuous radius₂ ∧ Continuous radius₃ :=
  have hc := isRadiusChange_innerMove.continuous
  ⟨hc.comp (by fun_prop), hc.comp (by fun_prop),
    hc.comp (isRadiusChange_innerRadius.continuous.comp (by fun_prop))⟩

theorem monotone_radius : StrictAntiOn radius₁ (Icc (1 / 2) 1) ∧
    StrictMonoOn radius₂ (Icc 0 1) ∧ StrictAntiOn radius₃ (Icc 0 1) :=
  have hm := isRadiusChange_innerMove.strictMono
  ⟨fun a _ b _ h => hm (by linarith),
    fun a _ b _ h => hm (lt_min ((min_le_left _ _).trans_lt (by linarith))
      ((min_le_right _ _).trans_lt (by linarith))),
    fun a _ b _ h => hm (isRadiusChange_innerRadius.strictMono (by linarith))⟩

theorem radius_values :
    radius₁ (1 / 2) = 7 / 4 ∧ radius₁ 1 = 172 / 120 ∧ radius₂ 1 = 172 / 120 ∧
      radius₂ 0 = 91 / 72 ∧ radius₃ 0 = 91 / 72 ∧ radius₃ 1 = 1 := by
  obtain ⟨v1, v2, v3, -⟩ := innerMove_values
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [radius₁, innerMove_eq (by norm_num)]; norm_num
  · rw [radius₁, show (15 : ℝ) / 8 - 1 / 4 = 13 / 8 by norm_num, v3]
  · rw [radius₂, show min ((4 + 1) / 3) ((11 : ℝ) / 8 + 1 / 4) = 13 / 8 by norm_num, v3]
  · rw [radius₂, show min ((4 + 0) / 3) ((11 : ℝ) / 8 + 0 / 4) = 4 / 3 by norm_num, v2]
  · rw [radius₃, show innerRadius (3 / 2 - 0 / 2) = 4 / 3 by norm_num [innerRadius], v2]
  · rw [radius₃, show innerRadius (3 / 2 - 1 / 2) = 1 by norm_num [innerRadius], v1]

theorem isRadialChain (x : Fin V.size) :
    IsRadialChain (chains F) x id (V.point x) (11 / 8) false radius₁ radius₂ radius₃ := by
  obtain ⟨r0, r1, r2, r3, r4, r5⟩ := radius_values
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, continuous_radius.1,
    continuous_radius.2.1, continuous_radius.2.2, monotone_radius.1, monotone_radius.2.1,
    monotone_radius.2.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show radialMap innerMove _ = _
    erw [(outerLeg_spec F x).2 s ⟨by linarith [hs.1], hs.2⟩]
    split_ifs with h
    · obtain rfl : s = 1 / 2 := le_antisymm h hs.1
      rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, F.edge_one, Stack.outerLeg, F.target_leg,
        Sum.elim_inr, annulusValue_point, Sum.elim_inl,
        radialMap_annulusPoint _ _ (by norm_num), annulusPoint_eq,
        radialMap_ofReal_mul _ _ (by norm_num [outerRadius])]
      norm_num [radius₁, outerRadius]
    · rw [annulusPoint_eq, radialMap_ofReal_mul _ _ (by linarith [hs.2]), radius₁]
      congr 3
      ring
  · show radialMap innerMove _ = _
    erw [(mid_spec F x).2 s hs]
    rw [radialMap_ofReal_mul _ _ (lt_min (by linarith [hs.1]) (by linarith [hs.1]))]
    rfl
  · show radialMap innerMove _ = _
    erw [(last_spec F x).2 s hs]
    rw [radialMap_ofReal_mul _ _
      (show 0 < innerRadius _ from lt_min (by linarith [hs.2]) (by linarith [hs.2]))]
    rfl
  all_goals simp only [cond_false, r0, r1, r2, r3, r4, r5]
  all_goals norm_num

/-- Points of the moved stack are from `7/4` on or on the ray of a point. -/
theorem point_cases (e : Fin (moved F).numEdges) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    7 / 4 ≤ ‖(moved F).edge e t‖ ∨
      ∃ (y : Fin V.size) (r : ℝ), 0 ≤ r ∧ (moved F).edge e t = (r : ℂ) * V.point y := by
  have hout : ∀ (f : Fin F.numEdges) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
      7 / 4 ≤ ‖radialMap innerMove (radialMap outerRadius (F.edge f s))‖ := fun f s hs => by
    have h := ((outerRadius_mem (r := ‖F.edge f s‖)).1 (F.edge_mem_closedAnnulus f hs)).1
    rwa [norm_radialMap isRadiusChange_innerMove, norm_radialMap isRadiusChange_outerRadius,
      innerMove_eq h]
  have hray : ∀ (y : Fin V.size) (r : ℝ), 0 < r → 0 ≤ innerMove r ∧
      radialMap innerMove ((r : ℂ) * V.point y) = (innerMove r : ℂ) * V.point y := fun y r hr =>
    ⟨isRadiusChange_innerMove.nonneg hr.le, radialMap_ofReal_mul _ _ hr⟩
  rcases Stack.exists_arc (identityGraph V) F e with ⟨f, rfl⟩ | ⟨f, rfl⟩
  · obtain ⟨⟨y, _ | _⟩, rfl⟩ := (Strands.half V).surjective f
    · obtain ⟨h1, h2⟩ := hray y (min ((4 + t) / 3) (11 / 8 + t / 4))
        (lt_min (by linarith [ht.1]) (by linarith [ht.1]))
      exact .inr ⟨y, _, h1, (congrArg (radialMap innerMove) ((mid_spec F y).2 t ht)).trans h2⟩
    · obtain ⟨h1, h2⟩ := hray y (innerRadius (3 / 2 - t / 2))
        (lt_min (by linarith [ht.2]) (by linarith [ht.2]))
      exact .inr ⟨y, _, h1, (congrArg (radialMap innerMove) ((last_spec F y).2 t ht)).trans h2⟩
  · show 7 / 4 ≤ ‖radialMap innerMove _‖ ∨ ∃ y r, 0 ≤ r ∧ radialMap innerMove _ = _
    rcases Stack.outer_cases (identityGraph V) F f with ⟨y, -, -, -, he⟩ | ⟨-, -, he⟩
    · rw [he t ht]
      split_ifs with h
      · exact .inl (hout f _ ⟨by linarith [ht.1], by linarith⟩)
      · obtain ⟨h1, h2⟩ := hray y (2 - (1 / 8 + t / 4)) (by linarith [ht.2])
        exact .inr ⟨y, _, h1, by rw [annulusPoint_eq]; exact h2⟩
    · rw [he t ht]; exact .inl (hout f t ht)

/-- A vertex of the moved stack is from `7/4` on or a vertex of a chain, on its ray. -/
theorem vertex_cases (v : Fin (moved F).numVertices) :
    7 / 4 ≤ ‖(moved F).vertex v‖ ∨ ∃ (y : Fin V.size) (r : ℝ), 0 ≤ r ∧
      (moved F).vertex v = (r : ℂ) * V.point y ∧
        (v = (chains F).near y ∨ v = (chains F).far y) := by
  have hm := isRadiusChange_innerMove
  rcases Stack.exists_place (identityGraph V) F v with ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨y, rfl⟩
  · obtain ⟨y, rfl⟩ := (Strands.middle V).surjective p
    refine .inr ⟨y, _, hm.nonneg (show (0 : ℝ) ≤ 4 / 3 by norm_num), ?_, .inr rfl⟩
    show radialMap innerMove _ = _
    erw [Stack.vertex_inner, Strands.vertex_middle]
    rw [radialMap_annulusPoint _ _ (by norm_num), annulusPoint_eq,
      radialMap_ofReal_mul _ _ (by norm_num [innerRadius])]
    norm_num [innerRadius]
  · left
    show _ ≤ ‖radialMap innerMove _‖
    have h := (Stack.norm_vertex_outer (identityGraph V) F p).1
    rw [norm_radialMap hm, innerMove_eq h.le]
    exact h.le
  · refine .inr ⟨y, _, hm.nonneg (show (0 : ℝ) ≤ 13 / 8 by norm_num), ?_, .inl rfl⟩
    show radialMap innerMove _ = _
    erw [Stack.vertex_junction]
    rw [annulusPoint_eq, radialMap_ofReal_mul _ _ (by norm_num)]
    norm_num

theorem isStraightChain (x : Fin V.size) :
    ∃ R δ, IsStraightChain (chains F) x R δ := by
  obtain ⟨δ, hδ, hδ', htube⟩ := exists_tube V x
  refine ⟨chainChart (V.point x) (11 / 8), min δ (1 / 25),
    isStraightChain_inward (isRadialChain F x) (X := V.colour x) (halfEdges_junction F x)
      (innerVertex_middle F x) ?_ ?_ ?_ ?_ (isChainChart_chainChart (lt_min hδ (by norm_num))
      fun w hw hw' => (chainFrame_mem_annulus _ (by norm_num) (by norm_num) (min_le_right _ _)
        hw hw').1) (fun _ _ => rfl)
      ?_ ?_⟩
  · show (stackData (identityGraph V) F).colour _ = _
    erw [Stack.colour_outer, F.colour_leg, annulusValue_colour]
    rfl
  · show (stackData (identityGraph V) F).colour _ = _
    erw [Stack.colour_inner]
    exact Strands.colour_half V (x, false)
  · exact exists_eqToHom_symm (Stack.vertexColour_junction (identityGraph V) F x)
  · exact exists_eqToHom_trans
      (exists_eqToHom_symm (Stack.vertexColour_inner (identityGraph V) F (Strands.middle V x)))
      (Strands.vertexColour_middle V x)
  · have near' : ∀ w : ℂ, |w.re| ≤ 1 / 5 → |w.im| ≤ min δ (1 / 25) →
        ¬ 7 / 4 ≤ ‖chainFrame (V.point x) (11 / 8) w‖ := fun w hw hw' h => by
      have := (chainFrame_mem_annulus (V := V) (W := W) (V.point x) (c := 11 / 8) (by norm_num)
        (by norm_num) (min_le_right δ _) hw hw').2.2
      linarith [(abs_le.1 hw).2, min_le_right δ (1 / 25 : ℝ)]
    refine ⟨fun e t ht w hw hw' he => ?_, fun v w hw hw' he => ?_⟩
    · rcases point_cases F e ht with h | ⟨y, r, hr, h⟩
      · rw [he] at h; exact absurd h (near' w hw hw')
      · exact (htube (11 / 8) (by norm_num) w hw (hw'.trans (min_le_left _ _)) y r hr
          (he.symm.trans h)).2
    · rcases vertex_cases F v with h | ⟨y, r, hr, h, -⟩
      · rw [he] at h; exact absurd h (near' w hw hw')
      · exact (htube (11 / 8) (by norm_num) w hw (hw'.trans (min_le_left _ _)) y r hr
          (he.symm.trans h)).2
  · intro v r hr he
    have hw : |((r : ℝ) : ℂ).re| ≤ 1 / 5 := by
      rw [Complex.ofReal_re, abs_le]; constructor <;> linarith [hr.1, hr.2]
    have hw' : |((r : ℝ) : ℂ).im| ≤ min δ (1 / 25) := by
      simp [hδ.le]
    rcases vertex_cases F v with h | ⟨y, s, hs, h, hv⟩
    · rw [he, chainChart_apply] at h
      have := (chainFrame_mem_annulus (V := V) (W := W) (V.point x) (c := 11 / 8) (by norm_num)
        (by norm_num) (min_le_right δ _) hw hw').2.2
      rw [Complex.ofReal_re] at this
      linarith [hr.2, min_le_right δ (1 / 25 : ℝ)]
    · obtain ⟨rfl, -⟩ := htube (11 / 8) (by norm_num) _ hw (hw'.trans (min_le_left _ _)) y s hs
        (he.symm.trans h)
      exact hv

variable (k : Type w) [Field k] [Preadditive C] [Linear k C]

/-- A graph with straight strands stacked inside it has its class. -/
theorem toSpace_stackGraph_identity :
    toSpace k _ _ _ (stackGraph (identityGraph V) F) = toSpace k _ _ _ F := by
  obtain ⟨-, -, ho1, ho2⟩ := outerRadius_mem (r := 0)
  obtain ⟨r0, r1, r2, r3, r4, r5⟩ := radius_values
  let N : ℝ → ℝ := fun t => chainPath radius₁ radius₂ radius₃ (max (1 / 4) (min t 1))
  have hN : ∀ t ∈ Icc (1 / 4 : ℝ) 1, N t = chainPath radius₁ radius₂ radius₃ t := fun t ht => by
    simp only [N, min_eq_left ht.2, max_eq_right ht.1]
  obtain ⟨hpc, hpm⟩ := chainPath_regular (o := false) continuous_radius.1 continuous_radius.2.1
    continuous_radius.2.2 monotone_radius.1 monotone_radius.2.1 monotone_radius.2.2
    (r1.trans r2.symm) (r3.trans r4.symm)
  have hNc : Continuous N := hpc.comp_continuous (by fun_prop) fun t =>
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  have hNm : StrictAntiOn N (Icc (1 / 4) 1) := fun a ha b hb h => by
    rw [hN a ha, hN b hb]; exact hpm ha hb h
  obtain ⟨e0, e1⟩ := chainPath_ends radius₁ radius₂ radius₃
  have hext : IsExtension 1 (1 / 4) outerRadius N :=
    isExtension_one ⟨by norm_num, by norm_num⟩ isRadiusChange_outerRadius ho2
      (by rw [hN _ (left_mem_Icc.2 (by norm_num)), e0, r0, ho1])
      (by rw [hN _ (right_mem_Icc.2 (by norm_num)), e1, r5])
      hNc.continuousOn hNm
  rw [← toSpace_extendGraph_inner k F hNc hNm hext,
    ← toSpace_mapRadial (stackGraph (identityGraph V) F) k isRadiusChange_innerMove
      innerMove_values.1 innerMove_values.2.2.2]
  have hleg : ∀ e : Fin F.numEdges, ‖F.edge e 1‖ = 1 ↔ ∃ x, e = Stack.outerLeg F x := fun e => by
    rw [F.edge_one]
    rcases Stack.outer_cases (identityGraph V) F e with
      ⟨x, hx, ht, -⟩ | ⟨hne, ⟨v, hv, -⟩ | ⟨x, hx, -⟩, -⟩
    · refine iff_of_true ?_ ⟨x, hx⟩
      rw [ht]; norm_num [norm_annulusPoint]
    · refine iff_of_false ?_ fun ⟨x, hx⟩ => hne x hx
      rw [hv]; exact fun h => (F.vertex_mem_annulus v).1.ne' h
    · refine iff_of_false ?_ fun ⟨y, hy⟩ => hne y hy
      rw [hx]; norm_num [norm_annulusPoint]
  refine toSpace_eq_extendGraph k (chains F) (isStraightChain F)
    (Stack.outerVertex (identityGraph V) F) (Stack.outerEdge (identityGraph V) F)
    (fun a b h => congrArg (fun s => s.2) (Sum.inr_injective (Sum.inl_injective
      ((Stack.place _ F).injective h))))
    (fun a b h => congrArg (fun s => s.2) (Sum.inr_injective ((Stack.arc _ F).injective h)))
    (fun v x => ⟨fun h => Sum.inl_ne_inr ((Stack.place _ F).injective h),
      fun h => Sum.inr_ne_inl (Sum.inl_injective ((Stack.place _ F).injective h))⟩)
    (fun e x => ⟨fun h => Sum.inr_ne_inl ((Stack.arc _ F).injective h),
      fun h => Sum.inr_ne_inl ((Stack.arc _ F).injective h)⟩)
    (fun v => ?_) (fun e => ?_) hext (fun v => ?_) (fun e => Stack.colour_outer _ F e)
    (fun v => Stack.halfEdges_outer _ F v) (fun v => Stack.vertexColour_outer _ F v)
    fun e t ht => ?_
  · rcases Stack.exists_place (identityGraph V) F v with ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨y, rfl⟩
    · obtain ⟨y, rfl⟩ := (Strands.middle V).surjective p
      exact .inr ⟨y, .inr rfl⟩
    · exact .inl ⟨p, rfl⟩
    · exact .inr ⟨y, .inl rfl⟩
  · rcases Stack.exists_arc (identityGraph V) F e with ⟨f, rfl⟩ | ⟨f, rfl⟩
    · obtain ⟨⟨y, _ | _⟩, rfl⟩ := (Strands.half V).surjective f
      exacts [.inr ⟨y, .inl rfl⟩, .inr ⟨y, .inr rfl⟩]
    · exact .inl ⟨f, rfl⟩
  · show radialMap innerMove _ = _
    rw [Stack.vertex_outer, radialMap_radialMap isRadiusChange_outerRadius]
    exact radialMap_congr (innerMove_eq
      (outerRadius_mem.1 (Ioo_subset_Icc_self (F.vertex_mem_annulus v))).1)
  have hfix : ∀ s ∈ Icc (0 : ℝ) 1, radialMap innerMove (radialMap outerRadius (F.edge e s)) =
      radialMap outerRadius (F.edge e s) := fun s hs => by
    rw [radialMap_radialMap isRadiusChange_outerRadius]
    exact radialMap_congr (innerMove_eq (outerRadius_mem.1 (F.edge_mem_closedAnnulus e hs)).1)
  rcases extendPath_cases (G := F) hext e with ⟨hne, hp⟩ | ⟨he, h1, h2⟩
  · rw [hp]
    erw [(chains F).path_of_ne (e := Stack.outerEdge _ F e) _ fun x _ h =>
      hne ((hleg e).2 ⟨x, congrArg (fun s => s.2) (Sum.inr_injective
        ((Stack.arc _ F).injective h))⟩)]
    rcases Stack.outer_cases (identityGraph V) F e with ⟨x, hx, -⟩ | ⟨-, -, hedge⟩
    · exact absurd ((hleg e).2 ⟨x, hx⟩) hne
    · show radialMap innerMove _ = _
      rw [hedge t ht, hfix t ht]
  · obtain ⟨x, rfl⟩ := (hleg e).1 he
    show (chains F).path Finset.univ ((chains F).first x) t = _
    rw [(chains F).path_first _ (Finset.mem_univ x)]
    rcases le_or_gt t (1 / 4) with h4 | h4
    · rw [h1 t ⟨ht.1, h4⟩, chainPath_of_le _ _ _ (by linarith)]
      show radialMap innerMove _ = _
      erw [(outerLeg_spec F x).2 _ ⟨by linarith [ht.1], by linarith⟩]
      rw [if_pos (by linarith), hfix _ ⟨by linarith [ht.1], by linarith⟩]
      congr 2
      ring
    · rw [h2 t ⟨h4.le, ht.2⟩, (isRadialChain F x).path.2.2 t ⟨h4.le, ht.2⟩,
        hN t ⟨h4.le, ht.2⟩, F.edge_one, Stack.outerLeg, F.target_leg]
      norm_num [annulusPoint]

end IdentityLeft

end Canon.StringNet
