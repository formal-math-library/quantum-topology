import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.AnnulusAssoc
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.AnnulusIsotopy
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Straightening

/-!
# Straight strands stacked outside

In a graph with straight strands stacked outside it, each junction and the vertex of its strand
are a chain on a ray; contracting the chains and drawing the legs back gives the graph.
-/

open CategoryTheory MonoidalCategory Set Function

noncomputable section

namespace Canon.StringNet

universe w v u

/-- The change of radius that puts the junctions and the vertices of the strands in the places of
a chain around `7/4`, fixing the radii up to `3/2` and `2`. -/
def outerMove (r : ℝ) : ℝ :=
  r + 1 / 9 * max 0 (min (r - 3 / 2) (1 / 8)) - 29 / 90 * max 0 (min (r - 13 / 8) (1 / 4)) +
    8 / 15 * max 0 (min (r - 15 / 8) (1 / 8))

theorem isRadiusChange_outerMove : IsRadiusChange outerMove := by
  refine ⟨by unfold outerMove; fun_prop, fun a b h => ?_, by norm_num [outerMove]⟩
  have k1 : max 0 (min (a - 3 / 2) (1 / 8 : ℝ)) ≤ max 0 (min (b - 3 / 2) (1 / 8)) :=
    max_le_max le_rfl (min_le_min (by linarith) le_rfl)
  have k3 : max 0 (min (a - 15 / 8) (1 / 8 : ℝ)) ≤ max 0 (min (b - 15 / 8) (1 / 8)) :=
    max_le_max le_rfl (min_le_min (by linarith) le_rfl)
  have k2 : max 0 (min (b - 13 / 8) (1 / 4 : ℝ)) - max 0 (min (a - 13 / 8) (1 / 4)) ≤ b - a := by
    rcases max_cases 0 (min (b - 13 / 8) (1 / 4 : ℝ)) with ⟨ht, ht'⟩ | ⟨ht, ht'⟩ <;>
      rcases max_cases 0 (min (a - 13 / 8) (1 / 4 : ℝ)) with ⟨hs, hs'⟩ | ⟨hs, hs'⟩ <;>
        rcases min_cases (a - 13 / 8) (1 / 4 : ℝ) with ⟨hs₁, hs₂⟩ | ⟨hs₁, hs₂⟩ <;>
          rcases min_cases (b - 13 / 8) (1 / 4 : ℝ) with ⟨ht₁, ht₂⟩ | ⟨ht₁, ht₂⟩ <;> linarith
  unfold outerMove
  linarith

theorem outerMove_eq {r : ℝ} (hr : r ≤ 3 / 2) : outerMove r = r := by
  rw [outerMove, max_eq_left ((min_le_left _ _).trans (by linarith)),
    max_eq_left ((min_le_left _ _).trans (by linarith)),
    max_eq_left ((min_le_left _ _).trans (by linarith))]
  ring

theorem outerMove_values :
    outerMove 1 = 1 ∧ outerMove (13 / 8) = 59 / 36 ∧ outerMove (15 / 8) = 217 / 120 ∧
      outerMove 2 = 2 := by
  refine ⟨outerMove_eq (by norm_num), ?_, ?_, ?_⟩ <;> norm_num [outerMove]

/-- A radial map on a positive multiple of a point of the circle. -/
theorem radialMap_ofReal_mul (f : ℝ → ℝ) (u : Circle) {r : ℝ} (hr : 0 < r) :
    radialMap f ((r : ℂ) * u) = (f r : ℂ) * u := by
  rw [radialMap, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, Circle.norm_coe,
    mul_one, ← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ hr.ne']

/-- A point of the annulus as a multiple of its direction. -/
theorem annulusPoint_eq (u : Circle) (t : ℝ) :
    annulusPoint u t = ((2 - t : ℝ) : ℂ) * (u : ℂ) := rfl

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C] {V W : BoundaryValue Circle C}
  (G : ColouredGraph SurfaceOrientation.plane annulus (annulusValue V W))

omit [PivotalCategory C] in
theorem Stack.innerLeg_injective {V W : BoundaryValue Circle C}
    (G : ColouredGraph SurfaceOrientation.plane annulus (annulusValue V W)) :
    Injective (Stack.innerLeg G) := fun x y h => by
  simpa using (annulusEnd V W).symm.injective (Sum.inr_injective
    ((G.target_leg _).symm.trans ((congrArg G.target h).trans (G.target_leg _))))

namespace IdentityRight

/-- The stack with the strands moved into place. -/
abbrev moved : ColouredGraph SurfaceOrientation.plane annulus (annulusValue V W) :=
  (stackGraph G (identityGraph W)).mapRadial isRadiusChange_outerMove outerMove_values.1
    outerMove_values.2.2.2

theorem outerLeg_identity (x : Fin W.size) :
    Stack.outerLeg (identityGraph W) x = Strands.half W (x, true) := by
  refine ((identityGraph W).existsUnique_leg _).unique ((identityGraph W).target_leg _) ?_
  exact (Strands.target_half W (x, true)).trans rfl

theorem half_false_ne_outerLeg (x y : Fin W.size) :
    Strands.half W (x, false) ≠ Stack.outerLeg (identityGraph W) y := by
  rw [outerLeg_identity]
  simp

theorem innerLeg_spec (x : Fin W.size) :
    (stackData G (identityGraph W)).target
        (Stack.innerEdge G _ (Stack.innerLeg G x)) = .inl (Stack.junction G _ x) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (stackData G (identityGraph W)).edge
          (Stack.innerEdge G _ (Stack.innerLeg G x)) t =
        if t ≤ 1 / 2 then radialMap innerRadius (G.edge (Stack.innerLeg G x) (2 * t))
        else annulusPoint (W.point x) (5 / 8 - t / 4) := by
  rcases Stack.inner_cases G (identityGraph W) (Stack.innerLeg G x) with
    ⟨y, hy, -, ht, he⟩ | ⟨h, -, -⟩
  · obtain rfl := Stack.innerLeg_injective G hy
    exact ⟨ht, he⟩
  · exact absurd rfl (h x)

theorem outerLeg_spec (x : Fin W.size) :
    (stackData G (identityGraph W)).target
        (Stack.outerEdge G (identityGraph W) (Strands.half W (x, true))) =
          .inl (Stack.junction G _ x) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (stackData G (identityGraph W)).edge
          (Stack.outerEdge G (identityGraph W) (Strands.half W (x, true))) t =
        ((15 / 8 - t / 4 : ℝ) : ℂ) * W.point x := by
  rcases Stack.outer_cases G (identityGraph W) (Strands.half W (x, true)) with
    ⟨y, hy, -, ht, he⟩ | ⟨h, -, -⟩
  · rw [outerLeg_identity] at hy
    obtain rfl : x = y := congrArg Prod.fst ((Strands.half W).injective hy)
    refine ⟨ht, fun t ht' => ?_⟩
    rw [he t ht']
    split_ifs with h
    · rw [show (identityGraph W).edge _ _ = _ from Strands.edge_half W _ _]
      simp only [cond_true]
      rw [radialMap_annulusPoint _ _ (by linarith), annulusPoint_eq]
      congr 2
      rw [outerRadius, min_eq_right (by linarith [ht'.1])]
      ring
    · rw [annulusPoint_eq]; congr 2; ring
  · exact absurd (outerLeg_identity x).symm (h x)

theorem last_spec (x : Fin W.size) :
    (stackData G (identityGraph W)).target
        (Stack.outerEdge G (identityGraph W) (Strands.half W (x, false))) =
          .inr ((annulusEnd V W).symm (.inr x)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (stackData G (identityGraph W)).edge
          (Stack.outerEdge G (identityGraph W) (Strands.half W (x, false))) t =
        ((15 / 8 + t / 8 : ℝ) : ℂ) * W.point x := by
  rcases Stack.outer_cases G (identityGraph W) (Strands.half W (x, false)) with
    ⟨y, hy, -, -, -⟩ | ⟨-, hor, he⟩
  · exact absurd hy (half_false_ne_outerLeg x y)
  · refine ⟨?_, fun t ht' => ?_⟩
    · have htg : (identityGraph W).target (Strands.half W (x, false)) =
          .inr ((annulusEnd W W).symm (.inr x)) := Strands.target_half W _
      rcases hor with ⟨v, hv, -⟩ | ⟨y, hy, ht⟩
      · rw [htg] at hv; simp at hv
      · rw [htg] at hy
        obtain rfl : x = y := by
          simpa using (annulusEnd W W).symm.injective (Sum.inr_injective hy)
        exact ht
    · rw [he t ht', show (identityGraph W).edge _ _ = _ from Strands.edge_half W _ _]
      simp only [cond_false]
      rw [radialMap_annulusPoint _ _ (by linarith [ht'.1]), annulusPoint_eq]
      congr 2
      rw [outerRadius, min_eq_right (by linarith [ht'.1])]
      ring

theorem outerVertex_middle (x : Fin W.size) :
    (stackData G (identityGraph W)).halfEdges
        (Stack.outerVertex G (identityGraph W) (Strands.middle W x)) =
      [(Stack.outerEdge G _ (Strands.half W (x, true)), true),
        (Stack.outerEdge G _ (Strands.half W (x, false)), true)] := by
  erw [Stack.halfEdges_outer, Strands.halfEdges_middle]
  rfl

theorem halfEdges_junction (x : Fin W.size) :
    (stackData G (identityGraph W)).halfEdges (Stack.junction G (identityGraph W) x) =
      [(Stack.innerEdge G _ (Stack.innerLeg G x), false),
        (Stack.outerEdge G _ (Strands.half W (x, true)), false)] := by
  rw [Stack.halfEdges_junction, outerLeg_identity]

/-- The chains of the moved stack: a leg, the inward half of its strand and the outward one. -/
def chains : Chains (moved G) (Fin W.size) where
  first x := Stack.innerEdge G _ (Stack.innerLeg G x)
  mid x := Stack.outerEdge G (identityGraph W) (Strands.half W (x, true))
  last x := Stack.outerEdge G (identityGraph W) (Strands.half W (x, false))
  near x := Stack.junction G _ x
  far x := Stack.outerVertex G (identityGraph W) (Strands.middle W x)
  bd x := (annulusEnd V W).symm (.inr x)
  target_first x := (innerLeg_spec G x).1
  target_mid x := (outerLeg_spec G x).1
  source_mid x := (Stack.source_outer G _ _).trans
    (congrArg _ (Strands.source_half W (x, true)))
  source_last x := (Stack.source_outer G _ _).trans
    (congrArg _ (Strands.source_half W (x, false)))
  target_last x := (last_spec G x).1
  colour_eq x := by
    show (stackData G (identityGraph W)).colour _ = (stackData G (identityGraph W)).colour _
    rw [Stack.colour_inner, Stack.innerLeg, G.colour_leg, annulusValue_colour]
    erw [Stack.colour_outer]
    exact (Strands.colour_half W (x, false)).symm
  mem_near x a ha := by
    rcases List.mem_cons.1 ((halfEdges_junction G x) ▸ ha) with h | h
    exacts [.inl h, .inr (List.mem_singleton.1 h)]
  mem_far x a ha := by
    rcases List.mem_cons.1 ((outerVertex_middle G x) ▸ ha) with h | h
    exacts [.inl h, .inr (List.mem_singleton.1 h)]
  first_ne_mid x h := Sum.inl_ne_inr ((Stack.arc G _).injective h)
  near_injective a b h := by simpa using (Stack.place G _).injective h
  far_injective a b h := (Strands.middle W).injective
    (congrArg (fun s => s.2) (Sum.inr_injective (Sum.inl_injective
      ((Stack.place G _).injective h))))

/-- The radius along a chain. -/
def radius₁ (s : ℝ) : ℝ := outerMove (11 / 8 + s / 4)

/-- The radius along the middle edge of a chain. -/
def radius₂ (s : ℝ) : ℝ := outerMove (15 / 8 - s / 4)

/-- The radius along the last edge of a chain. -/
def radius₃ (s : ℝ) : ℝ := outerMove (15 / 8 + s / 8)

theorem continuous_radius : Continuous radius₁ ∧ Continuous radius₂ ∧ Continuous radius₃ :=
  have hc := isRadiusChange_outerMove.continuous
  ⟨hc.comp (by fun_prop), hc.comp (by fun_prop), hc.comp (by fun_prop)⟩

theorem monotone_radius : StrictMonoOn radius₁ (Icc (1 / 2) 1) ∧
    StrictAntiOn radius₂ (Icc 0 1) ∧ StrictMonoOn radius₃ (Icc 0 1) :=
  have hm := isRadiusChange_outerMove.strictMono
  ⟨fun a _ b _ h => hm (by linarith), fun a _ b _ h => hm (by linarith),
    fun a _ b _ h => hm (by linarith)⟩

theorem isRadialChain (x : Fin W.size) :
    IsRadialChain (chains G) x id (W.point x) (7 / 4) true radius₁ radius₂ radius₃ := by
  obtain ⟨-, v1, v2, v3⟩ := outerMove_values
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, continuous_radius.1,
    continuous_radius.2.1, continuous_radius.2.2, monotone_radius.1, monotone_radius.2.1,
    monotone_radius.2.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show radialMap outerMove _ = _
    erw [(innerLeg_spec G x).2 s ⟨by linarith [hs.1], hs.2⟩]
    split_ifs with h
    · obtain rfl : s = 1 / 2 := le_antisymm h hs.1
      rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, G.edge_one, Stack.innerLeg, G.target_leg,
        Sum.elim_inr, annulusValue_point, Sum.elim_inr,
        radialMap_annulusPoint _ _ (by norm_num), annulusPoint_eq,
        radialMap_ofReal_mul _ _ (by norm_num [innerRadius])]
      norm_num [radius₁, innerRadius]
    · rw [annulusPoint_eq, radialMap_ofReal_mul _ _ (by linarith [hs.2]), radius₁]
      congr 3
      ring
  · show radialMap outerMove _ = _
    erw [(outerLeg_spec G x).2 s hs]
    rw [radialMap_ofReal_mul _ _ (by linarith [hs.2])]
    rfl
  · show radialMap outerMove _ = _
    erw [(last_spec G x).2 s hs]
    rw [radialMap_ofReal_mul _ _ (by linarith [hs.1])]
    rfl
  all_goals simp only [cond_true, radius₁, radius₂, radius₃]
  · rw [show (11 : ℝ) / 8 + 1 / 4 = 13 / 8 by norm_num, v1]; norm_num
  · rw [show (15 : ℝ) / 8 - 1 / 4 = 13 / 8 by norm_num, v1]; norm_num
  · rw [show (15 : ℝ) / 8 - 0 / 4 = 15 / 8 by norm_num, v2]; norm_num
  · rw [show (15 : ℝ) / 8 + 0 / 8 = 15 / 8 by norm_num, v2]; norm_num
  · rw [outerMove_eq (by norm_num)]; norm_num
  · rw [show (15 : ℝ) / 8 + 1 / 8 = 2 by norm_num, v3]; norm_num

/-- Points of the moved stack are within `3/2` or on the ray of a point. -/
theorem point_cases (e : Fin (moved G).numEdges) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(moved G).edge e t‖ ≤ 3 / 2 ∨
      ∃ (y : Fin W.size) (r : ℝ), 0 ≤ r ∧ (moved G).edge e t = (r : ℂ) * W.point y := by
  have hin : ∀ (f : Fin G.numEdges) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
      ‖radialMap outerMove (radialMap innerRadius (G.edge f s))‖ ≤ 3 / 2 := fun f s hs => by
    have h := ((innerRadius_mem (r := ‖G.edge f s‖)).1 (G.edge_mem_closedAnnulus f hs)).2
    rwa [norm_radialMap isRadiusChange_outerMove, norm_radialMap isRadiusChange_innerRadius,
      outerMove_eq h]
  have hray : ∀ (y : Fin W.size) (r : ℝ), 0 < r → 0 ≤ outerMove r ∧
      radialMap outerMove ((r : ℂ) * W.point y) = (outerMove r : ℂ) * W.point y := fun y r hr =>
    ⟨isRadiusChange_outerMove.nonneg hr.le, radialMap_ofReal_mul _ _ hr⟩
  rcases Stack.exists_arc G (identityGraph W) e with ⟨f, rfl⟩ | ⟨f, rfl⟩
  · show ‖radialMap outerMove _‖ ≤ _ ∨ ∃ y r, 0 ≤ r ∧ radialMap outerMove _ = _
    rcases Stack.inner_cases G (identityGraph W) f with ⟨y, -, -, -, he⟩ | ⟨-, -, he⟩
    · rw [he t ht]
      split_ifs with h
      · exact .inl (hin f _ ⟨by linarith [ht.1], by linarith⟩)
      · obtain ⟨h1, h2⟩ := hray y (2 - (5 / 8 - t / 4)) (by linarith [ht.1])
        exact .inr ⟨y, _, h1, by rw [annulusPoint_eq]; exact h2⟩
    · rw [he t ht]; exact .inl (hin f t ht)
  · obtain ⟨⟨y, _ | _⟩, rfl⟩ := (Strands.half W).surjective f
    · obtain ⟨h1, h2⟩ := hray y (15 / 8 + t / 8) (by linarith [ht.1])
      exact .inr ⟨y, _, h1, (congrArg (radialMap outerMove) ((last_spec G y).2 t ht)).trans h2⟩
    · obtain ⟨h1, h2⟩ := hray y (15 / 8 - t / 4) (by linarith [ht.2])
      exact .inr ⟨y, _, h1, (congrArg (radialMap outerMove) ((outerLeg_spec G y).2 t ht)).trans h2⟩

/-- A vertex of the moved stack is within `3/2` or a vertex of a chain, on its ray. -/
theorem vertex_cases (v : Fin (moved G).numVertices) :
    ‖(moved G).vertex v‖ ≤ 3 / 2 ∨ ∃ (y : Fin W.size) (r : ℝ), 0 ≤ r ∧
      (moved G).vertex v = (r : ℂ) * W.point y ∧
        (v = (chains G).near y ∨ v = (chains G).far y) := by
  have hm := isRadiusChange_outerMove
  rcases Stack.exists_place G (identityGraph W) v with ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨y, rfl⟩
  · left
    show ‖radialMap outerMove _‖ ≤ _
    have h := (Stack.norm_vertex_inner G (identityGraph W) p).2
    rw [norm_radialMap hm, outerMove_eq h.le]
    exact h.le
  · obtain ⟨y, rfl⟩ := (Strands.middle W).surjective p
    refine .inr ⟨y, _, hm.nonneg (show (0 : ℝ) ≤ 15 / 8 by norm_num), ?_, .inr rfl⟩
    show radialMap outerMove _ = _
    erw [Stack.vertex_outer, Strands.vertex_middle]
    rw [radialMap_annulusPoint _ _ (by norm_num), annulusPoint_eq,
      radialMap_ofReal_mul _ _ (by norm_num [outerRadius])]
    norm_num [outerRadius]
  · refine .inr ⟨y, _, hm.nonneg (show (0 : ℝ) ≤ 13 / 8 by norm_num), ?_, .inl rfl⟩
    show radialMap outerMove _ = _
    erw [Stack.vertex_junction]
    rw [annulusPoint_eq, radialMap_ofReal_mul _ _ (by norm_num)]
    norm_num

theorem isStraightChain (x : Fin W.size) :
    ∃ R δ, IsStraightChain (chains G) x R δ := by
  obtain ⟨δ, hδ, hδ', htube⟩ := exists_tube W x
  refine ⟨chainChart (W.point x) (7 / 4), min δ (1 / 25),
    isStraightChain_outward (isRadialChain G x) (X := W.colour x) (halfEdges_junction G x)
      (outerVertex_middle G x) ?_ ?_ ?_ ?_ (isChainChart_chainChart (lt_min hδ (by norm_num))
      fun w hw hw' => (chainFrame_mem_annulus _ (by norm_num) le_rfl (min_le_right _ _) hw hw').1)
      (fun _ _ => rfl)
      ?_ ?_⟩
  · show (stackData G (identityGraph W)).colour _ = _
    erw [Stack.colour_inner, G.colour_leg, annulusValue_colour]
    rfl
  · show (stackData G (identityGraph W)).colour _ = _
    erw [Stack.colour_outer]
    exact Strands.colour_half W (x, true)
  · exact exists_eqToHom_symm (Stack.vertexColour_junction G (identityGraph W) x)
  · exact exists_eqToHom_trans
      (exists_eqToHom_symm (Stack.vertexColour_outer G (identityGraph W) (Strands.middle W x)))
      (Strands.vertexColour_middle W x)
  · have far' : ∀ w : ℂ, |w.re| ≤ 1 / 5 → |w.im| ≤ min δ (1 / 25) →
        ¬ ‖chainFrame (W.point x) (7 / 4) w‖ ≤ 3 / 2 := fun w hw hw' h => by
      have := (chainFrame_mem_annulus (V := V) (W := W) (W.point x) (c := 7 / 4) (by norm_num)
        le_rfl (min_le_right δ _) hw hw').2.1
      linarith [(abs_le.1 hw).1]
    refine ⟨fun e t ht w hw hw' he => ?_, fun v w hw hw' he => ?_⟩
    · rcases point_cases G e ht with h | ⟨y, r, hr, h⟩
      · rw [he] at h; exact absurd h (far' w hw hw')
      · exact (htube (7 / 4) (by norm_num) w hw (hw'.trans (min_le_left _ _)) y r hr
          (he.symm.trans h)).2
    · rcases vertex_cases G v with h | ⟨y, r, hr, h, -⟩
      · rw [he] at h; exact absurd h (far' w hw hw')
      · exact (htube (7 / 4) (by norm_num) w hw (hw'.trans (min_le_left _ _)) y r hr
          (he.symm.trans h)).2
  · intro v r hr he
    have hw : |((r : ℝ) : ℂ).re| ≤ 1 / 5 := by
      rw [Complex.ofReal_re, abs_le]; constructor <;> linarith [hr.1, hr.2]
    have hw' : |((r : ℝ) : ℂ).im| ≤ min δ (1 / 25) := by
      simp [hδ.le]
    rcases vertex_cases G v with h | ⟨y, s, hs, h, hv⟩
    · rw [he, chainChart_apply] at h
      have := (chainFrame_mem_annulus (V := V) (W := W) (W.point x) (c := 7 / 4) (by norm_num)
        le_rfl (min_le_right δ _) hw hw').2.1
      rw [Complex.ofReal_re] at this
      linarith [hr.1]
    · obtain ⟨rfl, -⟩ := htube (7 / 4) (by norm_num) _ hw (hw'.trans (min_le_left _ _)) y s hs
        (he.symm.trans h)
      exact hv

variable (k : Type w) [Field k] [Preadditive C] [Linear k C]

/-- A graph with straight strands stacked outside it has its class. -/
theorem toSpace_stackGraph_identity :
    toSpace k _ _ _ (stackGraph G (identityGraph W)) = toSpace k _ _ _ G := by
  obtain ⟨-, -, hi1, hi2⟩ := innerRadius_mem (r := 0)
  let N : ℝ → ℝ := fun t => chainPath radius₁ radius₂ radius₃ (max (1 / 4) (min t 1))
  have hN : ∀ t ∈ Icc (1 / 4 : ℝ) 1, N t = chainPath radius₁ radius₂ radius₃ t := fun t ht => by
    simp only [N, min_eq_left ht.2, max_eq_right ht.1]
  obtain ⟨hpc, hpm⟩ := chainPath_regular (o := true) continuous_radius.1 continuous_radius.2.1
    continuous_radius.2.2 monotone_radius.1 monotone_radius.2.1 monotone_radius.2.2
    (by rw [radius₁, radius₂]; norm_num) (by rw [radius₂, radius₃]; norm_num)
  have hNc : Continuous N := hpc.comp_continuous (by fun_prop) fun t =>
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  have hNm : StrictMonoOn N (Icc (1 / 4) 1) := fun a ha b hb h => by
    rw [hN a ha, hN b hb]; exact hpm ha hb h
  obtain ⟨e0, e1⟩ := chainPath_ends radius₁ radius₂ radius₃
  have hext : IsExtension 2 (1 / 4) innerRadius N :=
    isExtension_two ⟨by norm_num, by norm_num⟩ isRadiusChange_innerRadius hi1
      (by rw [hN _ (left_mem_Icc.2 (by norm_num)), e0, hi2, radius₁,
        outerMove_eq (by norm_num)]; norm_num)
      (by
        rw [hN _ (right_mem_Icc.2 (by norm_num)), e1, radius₃,
          show (15 : ℝ) / 8 + 1 / 8 = 2 by norm_num]
        exact outerMove_values.2.2.2)
      hNc.continuousOn hNm
  rw [← toSpace_extendGraph_outer k G hNc hNm hext,
    ← toSpace_mapRadial (stackGraph G (identityGraph W)) k isRadiusChange_outerMove
      outerMove_values.1 outerMove_values.2.2.2]
  have hleg : ∀ e : Fin G.numEdges, ‖G.edge e 1‖ = 2 ↔ ∃ x, e = Stack.innerLeg G x := fun e => by
    rw [G.edge_one]
    rcases Stack.inner_cases G (identityGraph W) e with
      ⟨x, hx, ht, -⟩ | ⟨hne, ⟨v, hv, -⟩ | ⟨x, hx, -⟩, -⟩
    · refine iff_of_true ?_ ⟨x, hx⟩
      rw [ht]; simp [norm_annulusPoint]
    · refine iff_of_false ?_ fun ⟨x, hx⟩ => hne x hx
      rw [hv]; exact fun h => (G.vertex_mem_annulus v).2.ne h
    · refine iff_of_false ?_ fun ⟨y, hy⟩ => hne y hy
      rw [hx]; simp [norm_annulusPoint]
  refine toSpace_eq_extendGraph k (chains G) (isStraightChain G)
    (Stack.innerVertex G (identityGraph W)) (Stack.innerEdge G (identityGraph W))
    (fun a b h => Sum.inl_injective (Sum.inl_injective ((Stack.place G _).injective h)))
    (fun a b h => Sum.inl_injective ((Stack.arc G _).injective h))
    (fun v x => ⟨fun h => Sum.inl_ne_inr ((Stack.place G _).injective h),
      fun h => Sum.inl_ne_inr (Sum.inl_injective ((Stack.place G _).injective h))⟩)
    (fun e x => ⟨fun h => Sum.inl_ne_inr ((Stack.arc G _).injective h),
      fun h => Sum.inl_ne_inr ((Stack.arc G _).injective h)⟩)
    (fun v => ?_) (fun e => ?_) hext (fun v => ?_) (fun e => Stack.colour_inner G _ e)
    (fun v => Stack.halfEdges_inner G _ v) (fun v => Stack.vertexColour_inner G _ v)
    fun e t ht => ?_
  · rcases Stack.exists_place G (identityGraph W) v with ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨y, rfl⟩
    · exact .inl ⟨p, rfl⟩
    · obtain ⟨y, rfl⟩ := (Strands.middle W).surjective p
      exact .inr ⟨y, .inr rfl⟩
    · exact .inr ⟨y, .inl rfl⟩
  · rcases Stack.exists_arc G (identityGraph W) e with ⟨f, rfl⟩ | ⟨f, rfl⟩
    · exact .inl ⟨f, rfl⟩
    · obtain ⟨⟨y, _ | _⟩, rfl⟩ := (Strands.half W).surjective f
      exacts [.inr ⟨y, .inr rfl⟩, .inr ⟨y, .inl rfl⟩]
  · show radialMap outerMove _ = _
    rw [Stack.vertex_inner, radialMap_radialMap isRadiusChange_innerRadius]
    exact radialMap_congr (outerMove_eq
      (innerRadius_mem.1 (Ioo_subset_Icc_self (G.vertex_mem_annulus v))).2)
  have hfix : ∀ s ∈ Icc (0 : ℝ) 1, radialMap outerMove (radialMap innerRadius (G.edge e s)) =
      radialMap innerRadius (G.edge e s) := fun s hs => by
    rw [radialMap_radialMap isRadiusChange_innerRadius]
    exact radialMap_congr (outerMove_eq (innerRadius_mem.1 (G.edge_mem_closedAnnulus e hs)).2)
  rcases extendPath_cases (G := G) hext e with ⟨hne, hp⟩ | ⟨he, h1, h2⟩
  · rw [hp]
    erw [(chains G).path_of_ne (e := Stack.innerEdge G _ e) _ fun x _ h =>
      hne ((hleg e).2 ⟨x, Sum.inl_injective ((Stack.arc G _).injective h)⟩)]
    rcases Stack.inner_cases G (identityGraph W) e with ⟨x, hx, -⟩ | ⟨-, -, hedge⟩
    · exact absurd ((hleg e).2 ⟨x, hx⟩) hne
    · show radialMap outerMove _ = _
      rw [hedge t ht, hfix t ht]
  · obtain ⟨x, rfl⟩ := (hleg e).1 he
    show (chains G).path Finset.univ ((chains G).first x) t = _
    rw [(chains G).path_first _ (Finset.mem_univ x)]
    rcases le_or_gt t (1 / 4) with h4 | h4
    · rw [h1 t ⟨ht.1, h4⟩, chainPath_of_le _ _ _ (by linarith)]
      show radialMap outerMove _ = _
      erw [(innerLeg_spec G x).2 _ ⟨by linarith [ht.1], by linarith⟩]
      rw [if_pos (by linarith),
        hfix _ ⟨by linarith [ht.1], by linarith⟩]
      congr 2
      ring
    · rw [h2 t ⟨h4.le, ht.2⟩, (isRadialChain G x).path.2.2 t ⟨h4.le, ht.2⟩,
        hN t ⟨h4.le, ht.2⟩, G.edge_one, Stack.innerLeg, G.target_leg]
      simp [annulusPoint]
      ring

end IdentityRight

end Canon.StringNet
