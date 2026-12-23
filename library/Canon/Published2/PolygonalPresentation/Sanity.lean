import Canon.Published2.PolygonalPresentation

/-!
# Tests for voltages and derived surfaces

The gluing of the derived surface is compared with the rule of the source, the fibres of the
projection are shown to be the orbits of the group, and the branch points over the corners are found
for the word `a a⁻¹`.
-/

namespace Published2.PolygonalPresentationSanity

open Metric PolygonalPresentation

variable {ι L G : Type*} [Group G]

/-- The voltage of a signed letter is its image under the homomorphism of the free group that is
given by the voltages of the letters. -/
theorem sideVoltage_eq {ι L G : Type} [Group G] (S : VoltagePresentation ι L G) (s : L × Bool) :
    S.sideVoltage s = FreeGroup.lift S.voltage (FreeGroup.mk [s]) := by
  obtain ⟨a, _ | _⟩ := s <;> simp [VoltagePresentation.sideVoltage]

/-- Inverse letters have inverse voltages: who crosses a side and comes back has the old number. -/
theorem sideVoltage_inverse {ι L G : Type} [Group G] (S : VoltagePresentation ι L G) (a : L) :
    S.sideVoltage (a, false) = (S.sideVoltage (a, true))⁻¹ :=
  rfl

/-- Each copy of a side of the surface is a side of the derived surface. -/
theorem exists_side (S : VoltagePresentation ι L G) (s : S.Side) (g : G) :
    ∃ s' : S.derived.Side, (∀ t, s'.point t = ⟨(s.1, g), (s.point t).2⟩) ∧
      s'.label = ((s.label.1, if s.label.2 then g else g * S.sideVoltage s.label), s.label.2) :=
  ⟨⟨(s.1, g), s.2, s.2.2.trans_eq (List.length_map _).symm⟩,
    fun t => by simp [Side.point, VoltagePresentation.derived],
    List.getElem_map _⟩

/-- Two sides with inverse signed letters are glued in the derived surface such that the number of
the polygon is multiplied by the voltage of the side that one crosses. -/
theorem derived_glue (S : VoltagePresentation ι L G) (s s' : S.Side)
    (h : s.label = (s'.label.1, !s'.label.2)) (g : G) (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    S.derived.Glue ⟨(s.1, g), (s.point t).2⟩
      ⟨(s'.1, g * S.sideVoltage s.label), (s'.point (1 - t)).2⟩ := by
  obtain ⟨u, hu, hl⟩ := exists_side S s g
  obtain ⟨u', hu', hl'⟩ := exists_side S s' (g * S.sideVoltage s.label)
  rw [← hu, ← hu']
  refine .inverse u u' ?_ t ht
  rw [hl, hl', h]
  obtain ⟨a, _ | _⟩ := s'.label <;> simp [VoltagePresentation.sideVoltage]

/-- Sides with the same signed letter are glued in each copy separately. -/
theorem derived_glue_same (S : VoltagePresentation ι L G) (s s' : S.Side) (h : s.label = s'.label)
    (g : G) (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    S.derived.Glue ⟨(s.1, g), (s.point t).2⟩ ⟨(s'.1, g), (s'.point t).2⟩ := by
  obtain ⟨u, hu, hl⟩ := exists_side S s g
  obtain ⟨u', hu', hl'⟩ := exists_side S s' g
  rw [← hu, ← hu']
  exact .same u u' (by rw [hl, hl', h]) t ht

/-- If a point is glued to another one, then each copy of it is glued to some copy of the other. -/
theorem exists_mk_eq (S : VoltagePresentation ι L G) {x y : Σ _ : ι, closedBall (0 : ℂ) 1}
    (h : Relation.EqvGen S.Glue x y) :
    (∀ g, ∃ g', Quot.mk S.derived.Glue ⟨(x.1, g), x.2⟩ = Quot.mk _ ⟨(y.1, g'), y.2⟩) ∧
      ∀ g, ∃ g', Quot.mk S.derived.Glue ⟨(y.1, g), y.2⟩ = Quot.mk _ ⟨(x.1, g'), x.2⟩ := by
  induction h with
  | rel a b h =>
    obtain ⟨s, s', h, t, ht⟩ | ⟨s, s', h, t, ht⟩ := h
    · exact ⟨fun g => ⟨g, Quot.sound (derived_glue_same S s s' h g t ht)⟩,
        fun g => ⟨g, Quot.sound (derived_glue_same S s' s h.symm g t ht)⟩⟩
    · refine ⟨fun g => ⟨_, Quot.sound (derived_glue S s s' h g t ht)⟩,
        fun g => ⟨g * S.sideVoltage s'.label, Quot.sound ?_⟩⟩
      have := derived_glue S s' s (by rw [h]; simp) g (1 - t) (by simpa [and_comm] using ht)
      rwa [sub_sub_cancel] at this
  | refl => exact ⟨fun g => ⟨g, rfl⟩, fun g => ⟨g, rfl⟩⟩
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ h₁ h₂ =>
    constructor <;> intro g
    · obtain ⟨g', h⟩ := h₁.1 g
      obtain ⟨g'', h'⟩ := h₂.1 g'
      exact ⟨g'', h.trans h'⟩
    · obtain ⟨g', h⟩ := h₂.2 g
      obtain ⟨g'', h'⟩ := h₁.2 g'
      exact ⟨g'', h.trans h'⟩

/-- The fibres of the projection are the orbits of the group `G`, which acts on the numbers of the
polygons by multiplication from the left. -/
theorem projection_eq_iff (S : VoltagePresentation ι L G)
    (x y : Σ _ : ι × G, closedBall (0 : ℂ) 1) :
    S.projection (Quot.mk _ x) = S.projection (Quot.mk _ y) ↔
      ∃ h : G, Quot.mk S.derived.Glue ⟨(x.1.1, h * x.1.2), x.2⟩ = Quot.mk _ y := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := (exists_mk_eq S (Quot.eqvGen_exact h)).2 y.1.2
    exact ⟨g * x.1.2⁻¹, by simpa using hg.symm⟩
  · rintro ⟨h, hh⟩
    have := congrArg S.projection hh
    exact this

/-- If the numbers of the polygons, modulo an equivalence relation, can be read off from the letters
of the derived presentation, they can be read off from the points of the derived surface. -/
theorem number_eq {X : Type*} (S : VoltagePresentation ι L G) (f : G → X)
    (hf : ∀ s : S.derived.Side, f s.label.1.2 = f s.1.2) (x y : Σ _ : ι × G, closedBall (0 : ℂ) 1)
    (h : Quot.mk S.derived.Glue x = Quot.mk S.derived.Glue y) : f x.1.2 = f y.1.2 := by
  refine congrArg (Quot.lift (fun x => f x.1.2) fun x y hxy => ?_) h
  obtain ⟨s, s', h, t, -⟩ | ⟨s, s', h, t, -⟩ := hxy <;>
    exact (hf s).symm.trans ((congrArg (fun l => f l.1.2) h).trans (hf s'))

/-- Over a corner of the word `a a⁻¹`, which presents the sphere, the derived surface is branched:
two copies of the corner coincide exactly if their numbers differ by a power of the voltage. -/
theorem branch_point {G : Type} [Group G] (S : VoltagePresentation Unit Unit G)
    (hS : S.word () = [((), true), ((), false)]) (g h : G) :
    Quot.mk S.derived.Glue ⟨((), g), 1, by simp⟩ = Quot.mk S.derived.Glue ⟨((), h), 1, by simp⟩ ↔
      ∃ n : ℤ, h = g * S.voltage () ^ n := by
  obtain ⟨⟨u, hu⟩, v⟩ := S
  obtain rfl : u = fun _ => [((), true), ((), false)] := funext fun _ => hS
  set S : VoltagePresentation Unit Unit G := ⟨⟨fun _ => [((), true), ((), false)], hu⟩, v⟩
  constructor
  · intro hgh
    have hf (s : S.derived.Side) : (s.label.1.2 : G ⧸ Subgroup.zpowers (v ())) = s.1.2 := by
      obtain ⟨⟨⟨⟩, x⟩, k, hk⟩ := s
      obtain rfl | rfl : k = 0 ∨ k = 1 := by
        have : k < 2 := hk
        omega
      · rfl
      · exact QuotientGroup.eq.2 (by
          simp [S, Side.label, VoltagePresentation.derived, VoltagePresentation.sideVoltage])
    obtain ⟨n, hn⟩ := QuotientGroup.eq.1 (number_eq S _ hf _ _ hgh)
    exact ⟨n, eq_mul_of_inv_mul_eq hn.symm⟩
  · rintro ⟨n, rfl⟩
    have step (g : G) : Quot.mk S.derived.Glue ⟨((), g), 1, by simp⟩ =
        Quot.mk S.derived.Glue ⟨((), g * v ()), 1, by simp⟩ := by
      have h := Quot.sound (derived_glue S ⟨(), 0⟩ ⟨(), 1⟩ rfl g 0 (by simp))
      have h0 : (Side.point (P := S.toPolygonalPresentation) ⟨(), 0⟩ 0).2 = ⟨1, by simp⟩ :=
        Subtype.ext (by simp [Side.point])
      have h1 : (Side.point (P := S.toPolygonalPresentation) ⟨(), 1⟩ (1 - 0)).2 = ⟨1, by simp⟩ :=
        Subtype.ext (by norm_num [Side.point, S])
      rwa [h0, h1] at h
    induction n with
    | zero => simp
    | succ n ih => rw [ih, step, mul_assoc, ← zpow_add_one]
    | pred n ih => rw [ih, eq_comm, step, mul_assoc, ← zpow_add_one]; simp

/-- If all voltages are trivial, the derived surface consists of disjoint copies of the surface. -/
theorem trivial_voltage (S : VoltagePresentation ι L G) (hS : ∀ a, S.voltage a = 1)
    (x y : Σ _ : ι × G, closedBall (0 : ℂ) 1) :
    Quot.mk S.derived.Glue x = Quot.mk S.derived.Glue y ↔
      x.1.2 = y.1.2 ∧ Quot.mk S.Glue ⟨x.1.1, x.2⟩ = Quot.mk S.Glue ⟨y.1.1, y.2⟩ := by
  have hnum := number_eq S id fun s => by
    simp [Side.label, VoltagePresentation.derived, VoltagePresentation.sideVoltage, hS]
  refine ⟨fun h => ⟨hnum _ _ h, congrArg S.projection h⟩, ?_⟩
  rintro ⟨h, h'⟩
  obtain ⟨g, hg⟩ := (exists_mk_eq S (Quot.eqvGen_exact h')).1 x.1.2
  obtain rfl : x.1.2 = g := hnum _ _ hg
  rw [h] at hg
  rw [← hg, ← h]

end Published2.PolygonalPresentationSanity
