/-
Tests for Dehn's presentation of the knot group.
-/
import Canon.Published3.Knot.DehnPresentation
import Canon.Published3.Knot.WirtingerLabelling
import Canon.Diagram.Reduced
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.CombinatorialMap.PureGauge
import Canon.Lemmas.Diagram.CutCrossing

namespace Published3.Dehn

open Diagram Diagram.Example LinkDiagram Multiplicative

variable {D : PD} {hD : D.IsConnected} {b : Region D}

/-! ### Regions and generators -/

/-- Following an edge and turning counterclockwise leads to the next corner of a region. -/
theorem regionAt_rot_edge (d : D.Dart) : regionAt D (D.rot (D.edge d)) = regionAt D d :=
  congrArg Sum.inl (Quotient.sound (Equiv.Perm.SameCycle.symm ⟨1, rfl⟩))

/-- The region on the left of a strand is the one on the right of its edge seen from the other
end. -/
theorem regionAt_edge (d : D.Dart) : regionAt D (D.edge d) = regionAt D (D.rot d) := by
  rw [← regionAt_rot_edge (D.edge d), D.edge_edge]

/-- A crossing has two relators, one for each direction of the over strand, which are conjugate, so
that they give the same relation. -/
theorem isConj_relator_opp (d : D.Dart) : IsConj (relator d) (relator (D.opp d)) := by
  refine isConj_iff.2
    ⟨(FreeGroup.of (regionAt D d) * (FreeGroup.of (regionAt D (D.rot d)))⁻¹)⁻¹, ?_⟩
  rw [relator, relator, D.opp_opp]
  group

/-- Elements `y r` of a group, one for each region, satisfy all relations when `y b = 1` for the
base region and when, at every crossing, the two parts of the over strand have the same quotient of
the region on the right by the region on the left. -/
theorem forall_relators_iff {G : Type} [Group G] (b : Region D) (y : Region D → G) :
    (∀ w ∈ relators D b, FreeGroup.lift y w = 1) ↔ y b = 1 ∧ ∀ d, D.isOver d = true →
      y (regionAt D d) * (y (regionAt D (D.rot d)))⁻¹ =
        y (regionAt D (D.rot (D.opp d))) * (y (regionAt D (D.opp d)))⁻¹ := by
  have key : ∀ d : D.Dart, FreeGroup.lift y (relator d) = 1 ↔
      y (regionAt D d) * (y (regionAt D (D.rot d)))⁻¹ =
        y (regionAt D (D.rot (D.opp d))) * (y (regionAt D (D.opp d)))⁻¹ := fun d => by
    simp only [relator, map_mul, map_inv, FreeGroup.lift_apply_of]
    rw [mul_inv_eq_one, eq_mul_inv_iff_mul_eq]
  constructor
  · exact fun h => ⟨by simpa using h _ (Or.inl rfl),
      fun d hd => (key d).1 (h _ (Or.inr ⟨d, hd, rfl⟩))⟩
  · rintro ⟨h1, h2⟩ _ (rfl | ⟨d, hd, rfl⟩)
    exacts [by simpa using h1, (key d).2 (h2 d hd)]

/-- The generator of the base region is trivial. -/
theorem generator_self (b : Region D) : generator hD b b = 1 :=
  PresentedGroup.one_of_mem (Or.inl rfl)

/-- The regions `p`, `q`, `r`, `s` around a crossing, where `p` is on the right of the over strand
and `q` on its left, satisfy `x_p x_q⁻¹ x_r x_s⁻¹ = 1`. -/
theorem generator_crossing (hD : D.IsConnected) (b : Region D) {d : D.Dart}
    (hd : D.isOver d = true) :
    generator hD b (regionAt D d) * (generator hD b (regionAt D (D.rot d)))⁻¹ *
      generator hD b (regionAt D (D.opp d)) *
        (generator hD b (regionAt D (D.rot (D.opp d))))⁻¹ = 1 :=
  PresentedGroup.one_of_mem (rels := relators D b) (Or.inr ⟨d, hd, rfl⟩)

/-- Elements of a group, one for each region, that satisfy the relations come from a homomorphism
of the knot group. -/
theorem exists_hom {G : Type*} [Group G] (y : Region D → G) (hb : y b = 1)
    (hy : ∀ d, D.isOver d = true → y (regionAt D d) * (y (regionAt D (D.rot d)))⁻¹ *
      y (regionAt D (D.opp d)) * (y (regionAt D (D.rot (D.opp d))))⁻¹ = 1) :
    ∃ f : KnotGroup hD b →* G, ∀ r, f (generator hD b r) = y r := by
  refine ⟨PresentedGroup.toGroup (f := y) ?_, fun r => PresentedGroup.toGroup.of _⟩
  rintro _ (rfl | ⟨d, hd, rfl⟩)
  · rw [FreeGroup.lift_apply_of, hb]
  · simpa only [relator, map_mul, map_inv, FreeGroup.lift_apply_of] using hy d hd

/-- Homomorphisms from the knot group agree when they agree on the generators. -/
theorem hom_ext {G : Type*} [Group G] {f g : KnotGroup hD b →* G}
    (h : ∀ r, f (generator hD b r) = g (generator hD b r)) : f = g :=
  PresentedGroup.ext h

/-! ### Meridians -/

/-- The meridian at the other end of an edge is the inverse: the direction is reversed. -/
theorem meridian_edge (d : D.Dart) : meridian hD b (D.edge d) = (meridian hD b d)⁻¹ := by
  rw [meridian, regionAt_edge, regionAt_rot_edge, meridian, mul_inv_rev, inv_inv]

/-- The over strand has one meridian on both sides of a crossing. -/
theorem meridian_opp {d : D.Dart} (hd : D.isOver d = true) :
    meridian hD b (D.opp d) = (meridian hD b d)⁻¹ := by
  have h := generator_crossing hD b hd
  rw [mul_assoc _ (generator hD b (regionAt D (D.opp d)))] at h
  exact (inv_eq_of_mul_eq_one_right h).symm

/-- The four meridians around a crossing, all directed away from it, have product `1`. -/
theorem meridian_mul_meridian (hD : D.IsConnected) (b : Region D) (d : D.Dart) :
    meridian hD b d * meridian hD b (D.rot d) * meridian hD b (D.rot (D.rot d)) *
      meridian hD b (D.rot (D.rot (D.rot d))) = 1 := by
  have h : D.rot (D.rot (D.rot (D.rot d))) = d := by
    rw [D.rot_rot, D.rot_rot, D.opp_opp]
  simp only [meridian, h]
  group

/-! ### The Wirtinger presentation -/

/-- The sign of a crossing tells whether the over strand runs towards the dart that follows the end
at which the under strand arrives. -/
theorem sign_eq (o : D.Orientation) {d : D.Dart} (hd : D.isOver d = false) (ho : o.out d = false) :
    D.sign o d.1 = if o.out (D.rot d) = true then 1 else -1 := by
  have key : ∀ (t : Bool) (f : ZMod 4 → Bool), (∀ i, f (i + 2) = !f i) → ∀ i,
      (decide (i = 1 ∨ i = 3) == t) = false → f i = false →
        (if (f 0 == f 1) != t then (1 : ℤ) else -1) = if f (i + 1) = true then 1 else -1 := by
    decide
  exact key (D.oddOver d.1) (fun i => o.out (d.1, i)) (fun i => o.out_opp (d.1, i)) d.2
    ((D.isOver_eq _ _).symm.trans hd) ho

/-- The meridian of the strand at a dart in the direction of the orientation. -/
def directed (hD : D.IsConnected) (b : Region D) (o : D.Orientation) (d : D.Dart) :
    KnotGroup hD b :=
  if o.out d = true then meridian hD b d else (meridian hD b d)⁻¹

/-- The meridian does not change along an edge. -/
theorem directed_edge (o : D.Orientation) (d : D.Dart) :
    directed hD b o (D.edge d) = directed hD b o d := by
  rw [directed, directed, o.out_edge, meridian_edge, inv_inv]
  cases o.out d <;> rfl

/-- The meridian does not change along the over strand of a crossing. -/
theorem directed_opp (o : D.Orientation) {d : D.Dart} (hd : D.isOver d = true) :
    directed hD b o (D.opp d) = directed hD b o d := by
  rw [directed, directed, o.out_opp, meridian_opp hd, inv_inv]
  cases o.out d <;> rfl

/-- The meridians in the Dehn presentation as a function on the arcs of the diagram. -/
def arcMeridian (hD : D.IsConnected) (b : Region D) (o : D.Orientation) :
    Wirtinger.Arc D → KnotGroup hD b :=
  Sum.elim (Quotient.lift (directed hD b o) fun x y h => by
    have h' : Relation.EqvGen (fun d e => e = D.edge d ∨ D.isOver d = true ∧ e = D.opp d) x y := h
    clear h
    induction h' with
    | rel x y hxy =>
      rcases hxy with rfl | ⟨hx, rfl⟩
      · exact (directed_edge o x).symm
      · exact (directed_opp o hx).symm
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2) fun _ => 1

/-- The meridians in the Dehn presentation satisfy the Wirtinger relations. -/
theorem isLabelling_arcMeridian (hD : D.IsConnected) (b : Region D) (o : D.Orientation) :
    Wirtinger.IsLabelling o (arcMeridian hD b o) := by
  intro d hd ho
  have h1 : arcMeridian hD b o (Wirtinger.arcOf d) = (meridian hD b d)⁻¹ := if_neg (by simp [ho])
  have h2 : arcMeridian hD b o (Wirtinger.arcOf (D.opp d)) = meridian hD b (D.opp d) :=
    if_pos (by simp [o.out_opp, ho])
  have h3 : arcMeridian hD b o (Wirtinger.arcOf (D.rot d)) ^ D.sign o d.1 =
      meridian hD b (D.rot d) := by
    rw [sign_eq o hd ho]
    show directed hD b o (D.rot d) ^ _ = _
    rw [directed]
    cases o.out (D.rot d) <;> simp
  have h4 := meridian_mul_meridian hD b d
  have h5 : D.isOver (D.rot d) = true := (D.isOver_rot _ _).trans (by simp [hd])
  rw [D.rot_rot (D.rot d), meridian_opp h5, D.rot_rot] at h4
  rw [mul_inv_eq_one, mul_assoc] at h4
  rw [h1, h2, h3]
  exact (eq_inv_mul_of_mul_eq h4).symm

/-- The regions, edges and crossings of a diagram as the vertices, edges and faces of a map on the
sphere. -/
def regionMap (D : PD) : CombinatorialMapB D.Dart
    (Quotient (Equiv.Perm.SameCycle.setoid (D.rotPerm * D.edgePerm)))
    (Quotient (Equiv.Perm.SameCycle.setoid D.edgePerm)) D.Crossing where
  rot := (D.rotPerm * D.edgePerm)⁻¹
  flip := D.edgePerm
  vert := Quotient.mk _
  edge := Quotient.mk _
  face := Prod.fst
  flip_flip := D.edge_edge
  flip_ne := D.edge_ne
  vert_surjective := Quotient.mk_surjective
  edge_surjective := Quotient.mk_surjective
  face_surjective c := ⟨(c, 0), rfl⟩
  vert_eq_iff d d' := Quotient.eq.trans Equiv.Perm.sameCycle_inv.symm
  edge_eq_iff d d' := by
    refine Quotient.eq.trans ⟨?_, ?_⟩
    · rintro ⟨k, rfl⟩
      have h2 : D.edgePerm ^ (2 : ℤ) = 1 := Equiv.ext D.edge_edge
      rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
      · exact Or.inl (by rw [zpow_mul, h2, one_zpow]; rfl)
      · exact Or.inr (by rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one])
    · rintro (rfl | rfl)
      exacts [Equiv.Perm.SameCycle.refl _ _, ⟨1, rfl⟩]
  face_eq_iff d d' := by
    have h : ((D.rotPerm * D.edgePerm)⁻¹)⁻¹ * D.edgePerm = D.rotPerm :=
      Equiv.ext fun x => congrArg D.rotPerm (D.edge_edge x)
    rw [h]
    constructor
    · obtain ⟨c, i⟩ := d
      obtain ⟨c', j⟩ := d'
      rintro (rfl : c = c')
      exact (D.sameCycle_rotPerm c i).symm.trans (D.sameCycle_rotPerm c j)
    · exact CombinatorialMapB.eq_of_sameCycle (o := Prod.fst) fun _ => rfl

/-- For a connected diagram with a crossing this map lies on the sphere. -/
theorem regionMap_hasGenus (h : D.numPieces = 1) : (regionMap D).HasGenus 0 := by
  refine ⟨⟨⟨⟨0, D.numPieces_pos_iff.1 (by omega)⟩, 0⟩⟩, fun d d' => ?_, ?_⟩
  · have h1 := D.numOrbits_rotPerm_edgePerm
    rw [h, CombinatorialMapB.numOrbits, Nat.card_eq_one_iff_unique] at h1
    have h2 := Quotient.exact (h1.1.elim (Quotient.mk'' d') (Quotient.mk'' d))
    obtain ⟨s, hs⟩ := h2
    refine ⟨s.1, ?_, hs⟩
    refine (Subgroup.closure_le _).2 ?_ s.2
    have hf : D.edgePerm ∈ Subgroup.closure {(regionMap D).rot, (regionMap D).flip} :=
      Subgroup.subset_closure (Or.inr rfl)
    rintro _ (rfl | rfl)
    · have hr : (D.rotPerm * D.edgePerm)⁻¹ ∈
          Subgroup.closure {(regionMap D).rot, (regionMap D).flip} :=
        Subgroup.subset_closure (Or.inl rfl)
      have := Subgroup.mul_mem _ (Subgroup.inv_mem _ hr) (Subgroup.inv_mem _ hf)
      rwa [inv_inv, mul_inv_cancel_right] at this
    · exact hf
  · have h1 := D.numFaces_eq
    rw [PD.numFaces, numCycles_eq_natCard, h] at h1
    have h2 := D.numOrbits_edgePerm
    rw [CombinatorialMapB.numOrbits_singleton] at h2
    rw [h1, h2, Nat.card_fin]
    push_cast
    ring

/-- The meridian of the link group at a dart, directed away from the crossing. -/
def outward (o : D.Orientation) (d : D.Dart) : Wirtinger.LinkGroup D o :=
  if o.out d = true then Wirtinger.meridian o (Wirtinger.arcOf d)
  else (Wirtinger.meridian o (Wirtinger.arcOf d))⁻¹

/-- An edge of the diagram lies on one arc. -/
theorem arcOf_edge (d : D.Dart) : Wirtinger.arcOf (D.edge d) = Wirtinger.arcOf d :=
  congrArg Sum.inl (Quotient.sound
    (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl rfl))))

/-- An arc passes over at a crossing. -/
theorem arcOf_opp {d : D.Dart} (h : D.isOver d = true) :
    Wirtinger.arcOf (D.opp d) = Wirtinger.arcOf d :=
  congrArg Sum.inl (Quotient.sound
    (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨h, rfl⟩))))

theorem outward_edge (o : D.Orientation) (d : D.Dart) :
    outward o (D.edge d) = (outward o d)⁻¹ := by
  rw [outward, outward, o.out_edge, arcOf_edge]
  cases o.out d <;> simp

theorem outward_opp (o : D.Orientation) {d : D.Dart} (hd : D.isOver d = true) :
    outward o (D.opp d) = (outward o d)⁻¹ := by
  rw [outward, outward, o.out_opp, arcOf_opp hd]
  cases o.out d <;> simp

/-- The Wirtinger relation, read around the crossing from the end at which the under strand
arrives. -/
theorem outward_mul (o : D.Orientation) {d : D.Dart} (hd : D.isOver d = false)
    (ho : o.out d = false) : outward o d * outward o (D.rot d) * outward o (D.opp d) *
      outward o (D.rot (D.opp d)) = 1 := by
  have h := ((Wirtinger.homEquiv _ o) (MonoidHom.id _)).2 d hd ho
  have h5 : D.isOver (D.rot d) = true := (D.isOver_rot _ _).trans (by simp [hd])
  have e : D.rot (D.opp d) = D.opp (D.rot d) := by rw [← D.rot_rot, ← D.rot_rot]
  have h1 : outward o (D.rot (D.opp d)) = (outward o (D.rot d))⁻¹ := by rw [e, outward_opp o h5]
  have h2 : Wirtinger.meridian o (Wirtinger.arcOf (D.rot d)) ^ D.sign o d.1 =
      outward o (D.rot d) := by
    rw [sign_eq o hd ho, outward]
    cases o.out (D.rot d) <;> simp
  have h3 : outward o d = (Wirtinger.meridian o (Wirtinger.arcOf d))⁻¹ := if_neg (by simp [ho])
  have h4 : outward o (D.opp d) = Wirtinger.meridian o (Wirtinger.arcOf (D.opp d)) :=
    if_pos (by simp [o.out_opp, ho])
  have h6 : Wirtinger.meridian o (Wirtinger.arcOf d) * outward o (D.rot d) =
      outward o (D.rot d) * Wirtinger.meridian o (Wirtinger.arcOf (D.opp d)) := by
    rw [← h2]
    exact h
  rw [h1, h3, h4, mul_inv_eq_one, mul_assoc, ← h6, inv_mul_cancel_left]

/-- The product of the four meridians around a crossing, all directed away from it, is trivial. -/
theorem outward_cycle (o : D.Orientation) (d : D.Dart) : outward o d * outward o (D.rot d) *
    outward o (D.opp d) * outward o (D.rot (D.opp d)) = 1 := by
  have turn : ∀ {a b c e : Wirtinger.LinkGroup D o}, b * c * e * a = 1 → a * b * c * e = 1 :=
    fun {a b c e} h => by rw [mul_assoc a, mul_assoc a]; exact mul_eq_one_comm.1 h
  have arrives : ∀ x : D.Dart, D.isOver x = false → outward o x * outward o (D.rot x) *
      outward o (D.opp x) * outward o (D.rot (D.opp x)) = 1 := fun x hx => by
    cases hx' : o.out x
    · exact outward_mul o hx hx'
    · have h1 : D.isOver (D.opp x) = false := by
        rw [← D.rot_rot]
        exact (D.isOver_rot _ _).trans (by simp [PD.rot, D.isOver_rot x.1 x.2, hx])
      have h2 := outward_mul o h1 (by rw [o.out_opp, hx']; rfl)
      rw [D.opp_opp] at h2
      exact turn (turn h2)
  cases hd : D.isOver d
  · exact arrives d hd
  · have h1 := arrives (D.rot d) ((D.isOver_rot _ _).trans (by simp [hd]))
    rw [← D.rot_rot (D.rot d), D.rot_rot d, D.rot_rot (D.opp d), D.opp_opp] at h1
    exact turn h1

/-- **Dehn's presentation and Wirtinger's presentation** give the same group, for every connected
diagram with a crossing and every base region, and the same meridians. -/
theorem exists_wirtinger_equiv (hD : D.IsConnected) (h0 : D.numCrossings ≠ 0)
    (b : Region D) (o : D.Orientation) :
    ∃ e : Wirtinger.LinkGroup D o ≃* KnotGroup hD b, ∀ d, o.out d = true →
      e (Wirtinger.meridian o (Wirtinger.arcOf d)) = meridian hD b d := by
  obtain ⟨hl, hD'⟩ := hD.resolve_left fun h => h0 h.1
  have h : D.numPieces = 1 := D.connected_fromRel_adj_iff.1 hD'
  have hE : IsEmpty (Fin D.loops) := by rw [hl]; infer_instance
  -- the meridians form a flat function on the edges
  have hflat : (regionMap D).IsFlat (outward o) := by
    have e : (regionMap D).rot⁻¹ * (regionMap D).flip = D.rotPerm :=
      Equiv.ext fun x => congrArg D.rotPerm (D.edge_edge x)
    refine ⟨outward_edge o, fun d n hn => ?_⟩
    rw [e] at hn ⊢
    simp only [← Equiv.Perm.iterate_eq_pow] at hn ⊢
    refine CombinatorialMapB.prod_map_range_iterate_eq_one D.rotPerm _ d 4 (by norm_num)
      ?_ ?_ ?_ n hn
    · show D.rot (D.rot (D.rot (D.rot d))) = d
      rw [D.rot_rot, D.rot_rot, D.opp_opp]
    · have key : ∀ i : ZMod 4, i + 1 ≠ i ∧ i + 1 + 1 ≠ i ∧ i + 1 + 1 + 1 ≠ i := by decide
      intro j hj hj0 hjd
      have h2 := congrArg Prod.snd hjd
      interval_cases j
      exacts [(key d.2).1 h2, (key d.2).2.1 h2, (key d.2).2.2 h2]
    · have := outward_cycle o d
      rw [← D.rot_rot] at this
      simpa [List.range_succ, mul_assoc, D.rotPerm_apply] using this
  -- so they are the quotients of a function on the regions
  obtain ⟨g, hg⟩ := hflat.exists_potential (regionMap_hasGenus h)
  obtain ⟨b₀, hb₀⟩ : ∃ b₀, b = Sum.inl b₀ := by
    rcases b with b₀ | k
    exacts [⟨b₀, rfl⟩, isEmptyElim k.1]
  let y : Region D → Wirtinger.LinkGroup D o := Sum.elim (fun r => (g r)⁻¹ * g b₀) fun _ => 1
  have hy : ∀ d, y (regionAt D d) * (y (regionAt D (D.rot d)))⁻¹ = outward o d := fun d => by
    rw [← regionAt_edge]
    show (g _)⁻¹ * g b₀ * ((g _)⁻¹ * g b₀)⁻¹ = _
    rw [hg d]
    group
    rfl
  obtain ⟨F, hF⟩ := exists_hom (b := b) y (by rw [hb₀]; exact inv_mul_cancel _) fun d hd => by
    rw [hy, mul_assoc, hy, outward_opp o hd, mul_inv_cancel]
  have hFm : ∀ d, F (meridian hD b d) = outward o d := fun d => by
    rw [meridian, map_mul, map_inv, hF, hF, hy]
  let f := (Wirtinger.homEquiv (KnotGroup hD b) o).symm ⟨_, isLabelling_arcMeridian hD b o⟩
  have hf : ∀ a, f (Wirtinger.meridian o a) = arcMeridian hD b o a := fun a =>
    congrFun (congrArg Subtype.val ((Wirtinger.homEquiv (KnotGroup hD b) o).apply_symm_apply
      ⟨_, isLabelling_arcMeridian hD b o⟩)) a
  have hfo : ∀ d, f (outward o d) = meridian hD b d := fun d => by
    have h1 := hf (Wirtinger.arcOf d)
    change _ = directed hD b o d at h1
    rw [outward]
    cases hd : o.out d
    · rw [if_neg Bool.false_ne_true, map_inv, h1, directed, hd, if_neg Bool.false_ne_true, inv_inv]
    · rw [if_pos rfl, h1, directed, hd, if_pos rfl]
  refine ⟨MonoidHom.toMulEquiv f F ?_ ?_, fun d hd => ?_⟩
  · refine PresentedGroup.ext fun a => ?_
    rcases a with q | k
    · induction q using Quotient.inductionOn with
      | h d =>
        show F (f (Wirtinger.meridian o (Wirtinger.arcOf d))) =
          Wirtinger.meridian o (Wirtinger.arcOf d)
        have h1 := (congrArg F (hfo d)).trans (hFm d)
        rw [outward] at h1
        cases hd : o.out d <;> rw [hd] at h1
        · exact inv_injective (by simpa using h1)
        · simpa using h1
    · exact isEmptyElim k
  · refine hom_ext fun r => ?_
    rcases r with q | k
    · induction q using Quotient.inductionOn with
      | h d =>
        obtain ⟨d₀, rfl⟩ := Quotient.exists_rep b₀
        have hc : (f (y (regionAt D d)))⁻¹ * generator hD b (regionAt D d) =
            (f (y (regionAt D d₀)))⁻¹ * generator hD b (regionAt D d₀) := by
          refine CombinatorialMapB.eq_of_invariant (regionMap D) (regionMap_hasGenus h).2.1
            (fun x => (f (y (regionAt D x)))⁻¹ * generator hD b (regionAt D x))
            (fun x => ?_) (fun x => ?_) _ _
          · have h1 : regionAt D ((regionMap D).rot x) = regionAt D x :=
              congrArg Sum.inl (CombinatorialMapB.vert_rot_eq (regionMap D) x)
            simp only [h1]
          · have h1 : f (y (regionAt D x)) * (f (y (regionAt D (D.rot x))))⁻¹ =
                generator hD b (regionAt D x) * (generator hD b (regionAt D (D.rot x)))⁻¹ := by
              rw [← map_inv, ← map_mul, hy, hfo, meridian]
            show (f (y (regionAt D (D.edge x))))⁻¹ * generator hD b (regionAt D (D.edge x)) = _
            have h2 := congrArg (·⁻¹) h1
            simp only [mul_inv_rev, inv_inv] at h2
            rw [regionAt_edge, inv_mul_eq_iff_eq_mul, ← mul_assoc, h2, inv_mul_cancel_right]
        have hb1 : y (Sum.inl ⟦d₀⟧) = 1 := inv_mul_cancel _
        have hb2 : generator hD b (Sum.inl ⟦d₀⟧) = 1 := by rw [← hb₀, generator_self]
        change _ = (f (y (Sum.inl ⟦d₀⟧)))⁻¹ * generator hD b (Sum.inl ⟦d₀⟧) at hc
        rw [hb1, hb2, map_one, inv_one, one_mul, inv_mul_eq_one] at hc
        show f (F (generator hD b (regionAt D d))) = generator hD b (regionAt D d)
        rw [hF, hc]
    · exact isEmptyElim k.1
  · have := hfo d
    rwa [outward, hd, if_pos rfl] at this

/-! ### Examples -/

/-- The two regions of the round circle. -/
def side (t : Bool) : Region unknot := Sum.inr ((0 : Fin 1), t)

/-- The group of the round circle is infinite cyclic, generated by the loop through the region on
the other side of the circle than the base region. -/
theorem exists_unknot_equiv :
    ∃ (hD : unknot.IsConnected) (e : KnotGroup hD (side false) ≃* Multiplicative ℤ),
      e (generator hD _ (side true)) = ofAdd 1 := by
  have hE : IsEmpty unknot.Dart := ⟨fun d => d.1.elim0⟩
  let y : Region unknot → Multiplicative ℤ :=
    Sum.elim (fun _ => 1) fun k => if k.2 = true then ofAdd 1 else 1
  obtain ⟨f, hf⟩ := exists_hom (b := side false) y rfl isEmptyElim
  let x := generator (D := unknot) (by decide) (side false) (side true)
  refine ⟨by decide, MonoidHom.toMulEquiv f (zpowersHom _ x) (hom_ext fun r => ?_)
    (MonoidHom.ext_mint ?_), hf _⟩
  · show zpowersHom _ x (f (generator _ _ r)) = generator _ _ r
    rw [hf]
    rcases r with q | ⟨k, t⟩
    · exact Quotient.inductionOn q isEmptyElim
    · obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      cases t
      · exact (map_one _).trans (generator_self _).symm
      · exact zpow_one x
  · show f (zpowersHom _ x (ofAdd 1)) = ofAdd 1
    rw [zpowersHom_apply, toAdd_ofAdd, zpow_one, hf]
    rfl

/-- Permutations of three points, one for each of the five regions of the trefoil diagram, by their
corners. -/
def trefoilValue : trefoilRight.Dart → Equiv.Perm (Fin 3)
  | ((0 : Fin 3), 0) | ((1 : Fin 3), 0) | ((2 : Fin 3), 0) => 1
  | ((0 : Fin 3), 1) | ((1 : Fin 3), 3) => Equiv.swap 1 2
  | ((0 : Fin 3), 2) | ((1 : Fin 3), 2) | ((2 : Fin 3), 2) => finRotate 3
  | ((0 : Fin 3), 3) | ((2 : Fin 3), 1) => Equiv.swap 0 2
  | ((1 : Fin 3), 1) | ((2 : Fin 3), 3) => Equiv.swap 0 1

/-- The group of the trefoil is not commutative, as it maps onto the permutations of three points:
the trefoil is knotted. -/
theorem exists_mul_ne_mul_trefoil :
    ∃ (hD : trefoilRight.IsConnected)
      (x y : KnotGroup hD (regionAt trefoilRight ((0 : Fin 3), 0))), x * y ≠ y * x := by
  have h : ∀ d e, (trefoilRight.rotPerm * trefoilRight.edgePerm).SameCycle d e →
      trefoilValue d = trefoilValue e := fun d e =>
    CombinatorialMapB.eq_of_sameCycle (o := trefoilValue) (by decide)
  obtain ⟨f, hf⟩ := exists_hom (D := trefoilRight) (b := regionAt trefoilRight ((0 : Fin 3), 0))
    (Sum.elim (Quotient.lift trefoilValue h) fun _ => 1) rfl
    (show ∀ d : trefoilRight.Dart, trefoilRight.isOver d = true → trefoilValue d *
      (trefoilValue (trefoilRight.rot d))⁻¹ * trefoilValue (trefoilRight.opp d) *
        (trefoilValue (trefoilRight.rot (trefoilRight.opp d)))⁻¹ = 1 by decide)
  refine ⟨by decide, generator _ _ (regionAt trefoilRight ((0 : Fin 3), 1)),
    generator _ _ (regionAt trefoilRight ((0 : Fin 3), 2)), fun hxy => ?_⟩
  have h1 := congrArg f hxy
  rw [map_mul, map_mul, hf, hf] at h1
  exact absurd h1 (show ¬ trefoilValue ((0 : Fin 3), 1) * trefoilValue ((0 : Fin 3), 2) =
    trefoilValue ((0 : Fin 3), 2) * trefoilValue ((0 : Fin 3), 1) by decide)

end Published3.Dehn
