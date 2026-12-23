import Canon.Published2.PolygonalPresentation.Basic
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Tests for polygonal presentations

The sides of a polygon are arcs of its boundary circle, in counterclockwise order. The word `a a`
presents the projective plane, `a a⁻¹` the sphere, as do two polygons with the words `a` and `a⁻¹`,
`a b a⁻¹ b⁻¹` presents the torus, and `a a b` a Möbius band, whose boundary is computed.
-/

namespace Published2.PolygonalPresentation.Tests

open Metric Real

variable {ι L : Type*}

/-! ### Sides of polygons -/

/-- The sides of a polygon lie on its boundary circle. -/
theorem norm_point (P : PolygonalPresentation ι L) (s : P.Side) (t : ℝ) :
    ‖((s.point t).2 : ℂ)‖ = 1 :=
  Circle.norm_coe _

/-- The sides of the polygons cover their boundary circles. -/
theorem exists_point_eq {ι L : Type} (P : PolygonalPresentation ι L)
    (x : Σ _ : ι, closedBall (0 : ℂ) 1) (hx : ‖(x.2 : ℂ)‖ = 1) :
    ∃ s : P.Side, ∃ t ∈ Set.Icc (0 : ℝ) 1, s.point t = x := by
  obtain ⟨i, z⟩ := x
  have hn : 0 < ((P.word i).length : ℝ) :=
    Nat.cast_pos.2 (List.length_pos_iff.2 (P.word_ne_nil i))
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, (Circle.exp θ : ℂ) = z := ⟨Complex.arg z, by
    rw [Circle.coe_exp]
    simpa [hx] using Complex.norm_mul_exp_arg_mul_I (z : ℂ)⟩
  set r := Int.fract (θ / (2 * π)) * (P.word i).length with hr
  have hr0 : 0 ≤ r := mul_nonneg (Int.fract_nonneg _) hn.le
  have hr1 : r < (P.word i).length := by
    simpa using mul_lt_mul_of_pos_right (Int.fract_lt_one (θ / (2 * π))) hn
  refine ⟨⟨i, ⌊r⌋₊, (Nat.floor_lt hr0).2 hr1⟩, Int.fract r,
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))⟩
  have h1 : (⌊r⌋₊ : ℝ) + Int.fract r = r := by
    rw [natCast_floor_eq_intCast_floor hr0, Int.floor_add_fract]
  have h2 : 2 * π * (r / (P.word i).length) = θ - ⌊θ / (2 * π)⌋ * (2 * π) := by
    rw [hr, mul_div_assoc, div_self hn.ne', Int.fract]
    field_simp
  change (Circle.exp (2 * π * ((⌊r⌋₊ + Int.fract r) / (P.word i).length)) : ℂ) = z
  rw [h1, h2, Circle.exp_sub, Circle.exp_int_mul_two_pi, div_one, hθ]

/-- The sides of a square begin at the points `1`, `i`, `-1` and `-i`, counterclockwise. -/
theorem point_square {ι L : Type} (P : PolygonalPresentation ι L) (s : P.Side)
    (hs : (P.word s.1).length = 4) :
    ((s.point 0).2 : ℂ) = Complex.I ^ (s.2 : ℕ) := by
  have h4 : ((P.word s.1).length : ℝ) = 4 := by exact_mod_cast hs
  change (Circle.exp (2 * π * ((s.2 + 0) / (P.word s.1).length)) : ℂ) = _
  rw [h4, Circle.coe_exp]
  conv_rhs => rw [← Complex.exp_pi_div_two_mul_I, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- In the word `a b⁻¹ c` the sides with the letters `a`, `b` and `c` follow each other, and the
second one is directed clockwise. -/
theorem label_triangle (P : PolygonalPresentation Unit (Fin 3))
    (hP : P.word () = [(0, true), (1, false), (2, true)]) (s : P.Side) :
    (s.label.1 : ℕ) = s.2 ∧ (s.label.2 = false ↔ (s.2 : ℕ) = 1) := by
  obtain ⟨u, hu⟩ := P
  obtain rfl : u = fun _ => [(0, true), (1, false), (2, true)] := funext fun _ => hP
  obtain ⟨⟨⟩, k⟩ := s
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at k
  fin_cases k <;> simp [Side.label]

/-- Each side ends where the next one begins. -/
theorem point_one (P : PolygonalPresentation ι L) (i : ι) (k : ℕ)
    (hk : k + 1 < (P.word i).length) :
    Side.point (P := P) ⟨i, k, by omega⟩ 1 = Side.point (P := P) ⟨i, k + 1, hk⟩ 0 := by
  simp [Side.point]

/-! ### Realisations -/

/-- The realisation has the quotient topology. -/
theorem isQuotientMap_mk (P : PolygonalPresentation ι L) :
    Topology.IsQuotientMap (Quot.mk _ : (Σ _ : ι, closedBall (0 : ℂ) 1) → P.Realisation) :=
  isQuotientMap_quot_mk

/-- Finitely many polygons have a compact realisation. -/
theorem compactSpace_realisation [Finite ι] (P : PolygonalPresentation ι L) :
    CompactSpace P.Realisation :=
  (isQuotientMap_mk P).surjective.compactSpace (isQuotientMap_mk P).continuous

/-- Interior points of the polygons are not glued to other points. -/
theorem mk_eq_iff_of_norm_lt (P : PolygonalPresentation ι L) (x y : Σ _ : ι, closedBall (0 : ℂ) 1)
    (hx : ‖(x.2 : ℂ)‖ < 1) : (Quot.mk _ x : P.Realisation) = Quot.mk _ y ↔ x = y := by
  refine ⟨fun h => ?_, congrArg _⟩
  have key : ∀ a b, Relation.EqvGen P.Glue a b →
      (‖(a.2 : ℂ)‖ < 1 ∨ ‖(b.2 : ℂ)‖ < 1 → a = b) := by
    intro a b h
    induction h with
    | rel a b h => obtain ⟨s, s', -, t, -⟩ | ⟨s, s', -, t, -⟩ := h <;> simp [norm_point]
    | refl => simp
    | symm a b _ ih => exact fun h => (ih h.symm).symm
    | trans a b c _ _ h₁ h₂ =>
      rintro (h | h)
      · obtain rfl := h₁ (.inl h)
        exact h₂ (.inl h)
      · obtain rfl := h₂ (.inr h)
        exact h₁ (.inr h)
  exact key x y (Quot.eqvGen_exact h) (.inl hx)

/-- If an equivalence relation contains the gluing relation and relates only glued points, it tells
which points of the polygons give the same point of the realisation. -/
theorem mk_eq_mk_iff {X : Type*} {r E : X → X → Prop} (hE : Equivalence E)
    (h : ∀ a b, r a b → E a b) (h' : ∀ a b, E a b → Quot.mk r a = Quot.mk r b) (a b : X) :
    Quot.mk r a = Quot.mk r b ↔ E a b :=
  ⟨fun hab => hE.eqvGen_iff.1 ((Quot.eqvGen_exact hab).mono h), h' a b⟩

/-- Sides with the same signed letter are glued counterclockwise. -/
theorem mk_eq_of_same {P : PolygonalPresentation ι L} (s s' : P.Side) (h : s.label = s'.label)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) {z w : closedBall (0 : ℂ) 1} (hz : ((s.point t).2 : ℂ) = z)
    (hw : ((s'.point t).2 : ℂ) = w) : Quot.mk P.Glue ⟨s.1, z⟩ = Quot.mk P.Glue ⟨s'.1, w⟩ := by
  obtain rfl := Subtype.ext hz
  obtain rfl := Subtype.ext hw
  exact Quot.sound (.same s s' h t ht)

/-- Sides with inverse signed letters are glued in opposite directions. -/
theorem mk_eq_of_inverse {P : PolygonalPresentation ι L} (s s' : P.Side)
    (h : s.label = (s'.label.1, !s'.label.2)) {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    {z w : closedBall (0 : ℂ) 1} (hz : ((s.point t).2 : ℂ) = z)
    (hw : ((s'.point (1 - t)).2 : ℂ) = w) :
    Quot.mk P.Glue ⟨s.1, z⟩ = Quot.mk P.Glue ⟨s'.1, w⟩ := by
  obtain rfl := Subtype.ext hz
  obtain rfl := Subtype.ext hw
  exact Quot.sound (.inverse s s' h t ht)

/-- The second side of a polygon with two sides is opposite to the first one. -/
theorem exp_second (t : ℂ) : Complex.exp (2 * π * ((1 + t) / 2) * Complex.I) =
    -Complex.exp (2 * π * (t / 2) * Complex.I) := by
  rw [← Complex.exp_add_pi_mul_I]
  ring_nf

/-- The points of a side have absolute value one. -/
theorem norm_exp (t : ℝ) : ‖Complex.exp (2 * π * (t / 2) * Complex.I)‖ = 1 := by
  simpa using Complex.norm_exp_ofReal_mul_I (2 * π * (t / 2))

/-- Running through the second side of a polygon with two sides backwards is conjugate to running
through the first one. -/
theorem exp_reverse (t : ℝ) : Complex.exp (2 * π * ((1 - t) / 2) * Complex.I) =
    -(starRingEnd ℂ) (Complex.exp (2 * π * (t / 2) * Complex.I)) := by
  rw [← Complex.exp_conj, ← Complex.exp_add_pi_mul_I]
  simp only [map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  ring_nf

/-- The points of the side of a polygon with one side have absolute value one. -/
theorem norm_exp_one (t : ℝ) : ‖Complex.exp (2 * π * t * Complex.I)‖ = 1 := by
  simpa using Complex.norm_exp_ofReal_mul_I (2 * π * t)

/-- Running backwards through the side of a polygon with one side is conjugate to running through
it. -/
theorem exp_neg_one (t : ℝ) : Complex.exp (2 * π * (1 - t) * Complex.I) =
    (starRingEnd ℂ) (Complex.exp (2 * π * t * Complex.I)) := by
  rw [← Complex.exp_conj, ← Complex.exp_periodic.sub_eq]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  ring_nf

/-- The word `a a` presents the projective plane: two points of the disc are identified exactly if
they are antipodal points of its boundary. -/
theorem projectivePlane (P : PolygonalPresentation Unit Unit)
    (hP : P.word () = [((), true), ((), true)]) (z w : closedBall (0 : ℂ) 1) :
    (Quot.mk _ ⟨(), z⟩ : P.Realisation) = Quot.mk _ ⟨(), w⟩ ↔
      z = w ∨ ‖(z : ℂ)‖ = 1 ∧ (w : ℂ) = -z := by
  obtain ⟨u, hu⟩ := P
  obtain rfl : u = fun _ => [((), true), ((), true)] := funext fun _ => hP
  refine (mk_eq_mk_iff (E := fun x y : Σ _ : Unit, closedBall (0 : ℂ) 1 =>
    x.2 = y.2 ∨ ‖(x.2 : ℂ)‖ = 1 ∧ (y.2 : ℂ) = -x.2) ⟨fun _ => .inl rfl, ?_, ?_⟩ ?_ ?_ _ _)
  · rintro ⟨_, x⟩ ⟨_, y⟩ (h | ⟨h, h'⟩)
    · exact .inl h.symm
    · exact .inr (by simp_all)
  · rintro ⟨_, x⟩ ⟨_, y⟩ ⟨_, z⟩ (rfl | ⟨h₁, h₂⟩) (rfl | ⟨h₃, h₄⟩)
    · exact .inl rfl
    · exact .inr ⟨h₃, h₄⟩
    · exact .inr ⟨h₁, h₂⟩
    · exact .inl (Subtype.ext (by simp_all))
  · rintro _ _ (⟨⟨_, k⟩, ⟨_, l⟩, h, t, -⟩ | ⟨⟨_, k⟩, ⟨_, l⟩, h, t, -⟩) <;> revert h <;>
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at k l <;>
      fin_cases k <;> fin_cases l <;> simp [Side.point, Side.label, exp_second, norm_exp]
  · rintro ⟨⟨⟩, x⟩ ⟨⟨⟩, y⟩ (rfl | ⟨h, h'⟩)
    · rfl
    · obtain ⟨⟨⟨⟩, k⟩, t, ht, hx⟩ := exists_point_eq ⟨_, hu⟩ ⟨(), x⟩ h
      replace hx : _ = (x : ℂ) := congrArg (fun p => (p.2 : ℂ)) hx
      simp only at h'
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at k
      fin_cases k
      · exact mk_eq_of_same (P := ⟨_, hu⟩) ⟨(), 0⟩ ⟨(), 1⟩ rfl ht hx
          (by simp [Side.point, exp_second, ← hx, h'])
      · exact mk_eq_of_same (P := ⟨_, hu⟩) ⟨(), 1⟩ ⟨(), 0⟩ rfl ht hx
          (by simp [Side.point, exp_second, ← hx, h'])

/-- The word `a a⁻¹` presents the sphere: two points of the disc are identified exactly if they are
conjugate points of its boundary. -/
theorem sphere (P : PolygonalPresentation Unit Unit)
    (hP : P.word () = [((), true), ((), false)]) (z w : closedBall (0 : ℂ) 1) :
    (Quot.mk _ ⟨(), z⟩ : P.Realisation) = Quot.mk _ ⟨(), w⟩ ↔
      z = w ∨ ‖(z : ℂ)‖ = 1 ∧ (w : ℂ) = (starRingEnd ℂ) z := by
  obtain ⟨u, hu⟩ := P
  obtain rfl : u = fun _ => [((), true), ((), false)] := funext fun _ => hP
  refine (mk_eq_mk_iff (E := fun x y : Σ _ : Unit, closedBall (0 : ℂ) 1 =>
    x.2 = y.2 ∨ ‖(x.2 : ℂ)‖ = 1 ∧ (y.2 : ℂ) = (starRingEnd ℂ) x.2)
    ⟨fun _ => .inl rfl, ?_, ?_⟩ ?_ ?_ _ _)
  · rintro ⟨_, x⟩ ⟨_, y⟩ (h | ⟨h, h'⟩)
    · exact .inl h.symm
    · exact .inr (by simp_all)
  · rintro ⟨_, x⟩ ⟨_, y⟩ ⟨_, z⟩ (rfl | ⟨h₁, h₂⟩) (rfl | ⟨h₃, h₄⟩)
    · exact .inl rfl
    · exact .inr ⟨h₃, h₄⟩
    · exact .inr ⟨h₁, h₂⟩
    · exact .inl (Subtype.ext (by simp_all))
  · rintro _ _ (⟨⟨_, k⟩, ⟨_, l⟩, h, t, -⟩ | ⟨⟨_, k⟩, ⟨_, l⟩, h, t, -⟩) <;> revert h <;>
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at k l <;>
      fin_cases k <;> fin_cases l <;>
      simp [Side.point, Side.label, exp_second, exp_reverse, norm_exp]
  · rintro ⟨⟨⟩, x⟩ ⟨⟨⟩, y⟩ (rfl | ⟨h, h'⟩)
    · rfl
    · obtain ⟨⟨⟨⟩, k⟩, t, ht, hx⟩ := exists_point_eq ⟨_, hu⟩ ⟨(), x⟩ h
      replace hx : _ = (x : ℂ) := congrArg (fun p => (p.2 : ℂ)) hx
      simp only at h'
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at k
      fin_cases k
      · exact mk_eq_of_inverse (P := ⟨_, hu⟩) ⟨(), 0⟩ ⟨(), 1⟩ rfl ht hx
          (by simp [Side.point, exp_second, exp_reverse, ← hx, h'])
      · exact mk_eq_of_inverse (P := ⟨_, hu⟩) ⟨(), 1⟩ ⟨(), 0⟩ rfl ht hx
          (by simp [Side.point, exp_second, exp_reverse, ← hx, h'])

/-- Two polygons with the words `a` and `a⁻¹` present the sphere, too: two discs are glued along their
boundary circles, each point to its complex conjugate. -/
theorem sphere_of_two_discs (P : PolygonalPresentation Bool Unit)
    (h₁ : P.word true = [((), true)]) (h₂ : P.word false = [((), false)])
    (z w : closedBall (0 : ℂ) 1) :
    (Quot.mk _ ⟨true, z⟩ : P.Realisation) = Quot.mk _ ⟨false, w⟩ ↔
      ‖(z : ℂ)‖ = 1 ∧ (w : ℂ) = (starRingEnd ℂ) z := by
  obtain ⟨u, hu⟩ := P
  obtain rfl : u = fun b => [((), b)] := funext fun | true => h₁ | false => h₂
  refine (mk_eq_mk_iff (E := fun x y : Σ _ : Bool, closedBall (0 : ℂ) 1 =>
    x = y ∨ x.1 ≠ y.1 ∧ ‖(x.2 : ℂ)‖ = 1 ∧ (y.2 : ℂ) = (starRingEnd ℂ) x.2)
    ⟨fun _ => .inl rfl, ?_, ?_⟩ ?_ ?_ _ _).trans (by simp)
  · rintro x y (h | ⟨h, h', h''⟩)
    · exact .inl h.symm
    · exact .inr ⟨h.symm, by simp_all⟩
  · rintro x y z (rfl | ⟨h₁, h₂, h₃⟩) (rfl | ⟨h₄, h₅, h₆⟩)
    · exact .inl rfl
    · exact .inr ⟨h₄, h₅, h₆⟩
    · exact .inr ⟨h₁, h₂, h₃⟩
    · exact .inl (Sigma.ext ((Bool.eq_not.2 h₁).trans (by rw [Bool.eq_not.2 h₄, Bool.not_not]))
        (heq_of_eq (Subtype.ext (by simp_all))))
  · rintro _ _ (⟨⟨b, k⟩, ⟨b', l⟩, h, t, -⟩ | ⟨⟨b, k⟩, ⟨b', l⟩, h, t, -⟩) <;> revert h <;>
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at k l <;>
      fin_cases k <;> fin_cases l <;> cases b <;> cases b' <;>
      simp [Side.point, Side.label, exp_neg_one, norm_exp_one]
  · rintro ⟨b, x⟩ ⟨b', y⟩ (h | ⟨h, h', h''⟩)
    · rw [h]
    · obtain ⟨⟨c, k⟩, t, ht, hx⟩ := exists_point_eq ⟨_, hu⟩ ⟨b, x⟩ h'
      obtain rfl : c = b := congrArg Sigma.fst hx
      replace hx : _ = (x : ℂ) := congrArg (fun p => (p.2 : ℂ)) hx
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at k
      fin_cases k
      refine mk_eq_of_inverse (P := ⟨_, hu⟩) ⟨c, 0⟩ ⟨b', 0⟩ ?_ ht hx ?_
      · simpa [Side.label] using Bool.eq_not.2 h
      · simp only at h''
        simp [Side.point, exp_neg_one, ← hx, h'']

/-- So the two discs are connected with each other. -/
theorem connectedSpace_two_discs (P : PolygonalPresentation Bool Unit)
    (h₁ : P.word true = [((), true)]) (h₂ : P.word false = [((), false)]) :
    ConnectedSpace P.Realisation := by
  have hc (b : Bool) : IsConnected (Set.range fun z : closedBall (0 : ℂ) 1 =>
      (Quot.mk _ ⟨b, z⟩ : P.Realisation)) := by
    have := isConnected_iff_connectedSpace.1
      ((convex_closedBall (0 : ℂ) 1).isConnected ⟨0, by simp⟩)
    exact isConnected_range ((isQuotientMap_mk P).continuous.comp (continuous_sigmaMk (i := b)))
  have h : (Set.univ : Set P.Realisation) = Set.range (fun z => (Quot.mk _ ⟨true, z⟩)) ∪
      Set.range fun z => Quot.mk _ ⟨false, z⟩ := by
    refine (Set.eq_univ_of_forall ?_).symm
    rintro ⟨_ | _, z⟩
    exacts [.inr ⟨z, rfl⟩, .inl ⟨z, rfl⟩]
  rw [connectedSpace_iff_univ, h]
  refine (hc true).union ⟨Quot.mk _ ⟨true, 1, by simp⟩, ⟨_, rfl⟩, ⟨1, by simp⟩, ?_⟩ (hc false)
  exact ((sphere_of_two_discs P h₁ h₂ _ _).2 (by simp)).symm

/-- The word `a b a⁻¹ b⁻¹` presents the torus. It is closed: there is no free side. -/
theorem torus_closed (P : PolygonalPresentation Unit (Fin 2))
    (hP : P.word () = [(0, true), (1, true), (0, false), (1, false)]) : P.freeBoundary = ∅ := by
  obtain ⟨u, hu⟩ := P
  obtain rfl : u = fun _ => [(0, true), (1, true), (0, false), (1, false)] := funext fun _ => hP
  refine Set.eq_empty_iff_forall_notMem.2 ?_
  rintro _ ⟨⟨⟨⟩, k⟩, hk, -⟩
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at k
  fin_cases k
  · exact absurd (congrArg (fun s => (s.2 : ℕ)) (hk ⟨(), 2⟩ rfl)) (by simp)
  · exact absurd (congrArg (fun s => (s.2 : ℕ)) (hk ⟨(), 3⟩ rfl)) (by simp)
  · exact absurd (congrArg (fun s => (s.2 : ℕ)) (hk ⟨(), 0⟩ rfl)) (by simp)
  · exact absurd (congrArg (fun s => (s.2 : ℕ)) (hk ⟨(), 1⟩ rfl)) (by simp)

/-- All four corners of the polygon give one point of the torus. -/
theorem torus_corner (P : PolygonalPresentation Unit (Fin 2))
    (hP : P.word () = [(0, true), (1, true), (0, false), (1, false)]) :
    (Quot.mk _ ⟨(), 1, by simp⟩ : P.Realisation) = Quot.mk _ ⟨(), -Complex.I, by simp⟩ ∧
    (Quot.mk _ ⟨(), Complex.I, by simp⟩ : P.Realisation) = Quot.mk _ ⟨(), -1, by simp⟩ ∧
    (Quot.mk _ ⟨(), Complex.I, by simp⟩ : P.Realisation) = Quot.mk _ ⟨(), 1, by simp⟩ := by
  obtain ⟨u, hu⟩ := P
  obtain rfl : u = fun _ => [(0, true), (1, true), (0, false), (1, false)] := funext fun _ => hP
  have h1 : Complex.exp (2 * π * (1 / 4) * Complex.I) = Complex.I := by
    rw [show 2 * (π : ℂ) * (1 / 4) * Complex.I = π / 2 * Complex.I by ring]
    exact Complex.exp_pi_div_two_mul_I
  have h2 : Complex.exp (2 * π * (1 / 2) * Complex.I) = -1 := by
    rw [show 2 * (π : ℂ) * (1 / 2) * Complex.I = π * Complex.I by ring, Complex.exp_pi_mul_I]
  have h3 : Complex.exp (2 * π * (3 / 4) * Complex.I) = -Complex.I := by
    rw [show 2 * (π : ℂ) * (3 / 4) * Complex.I = π * Complex.I + π / 2 * Complex.I by ring,
      Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I, neg_one_mul]
  refine ⟨mk_eq_of_inverse (P := ⟨_, hu⟩) ⟨(), 0⟩ ⟨(), 2⟩ rfl (t := 0) (by simp) ?_ ?_,
    mk_eq_of_inverse (P := ⟨_, hu⟩) ⟨(), 0⟩ ⟨(), 2⟩ rfl (t := 1) (by simp) ?_ ?_,
    mk_eq_of_inverse (P := ⟨_, hu⟩) ⟨(), 1⟩ ⟨(), 3⟩ rfl (t := 0) (by simp) ?_ ?_⟩ <;>
  norm_num [Side.point, h1, h2, h3]

/-- The word `a a b` presents a Möbius band. Its boundary is the side `b`, the last third of the
boundary circle of the polygon. -/
theorem moebius (P : PolygonalPresentation Unit (Fin 2))
    (hP : P.word () = [(0, true), (0, true), (1, true)]) (x : P.Realisation) :
    x ∈ P.freeBoundary ↔ ∃ θ ∈ Set.Icc (4 * π / 3) (2 * π), ∃ z : closedBall (0 : ℂ) 1,
      (z : ℂ) = Circle.exp θ ∧ x = Quot.mk _ ⟨(), z⟩ := by
  obtain ⟨u, hu⟩ := P
  obtain rfl : u = fun _ => [(0, true), (0, true), (1, true)] := funext fun _ => hP
  constructor
  · rintro ⟨⟨⟨⟩, k⟩, hk, t, ht, rfl⟩
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at k
    fin_cases k
    · exact absurd (congrArg (fun s => (s.2 : ℕ)) (hk ⟨(), 1⟩ rfl)) (by simp)
    · exact absurd (congrArg (fun s => (s.2 : ℕ)) (hk ⟨(), 0⟩ rfl)) (by simp)
    · exact ⟨2 * π * ((2 + t) / 3), ⟨by nlinarith [ht.1, pi_pos], by nlinarith [ht.2, pi_pos]⟩,
        _, rfl, rfl⟩
  · rintro ⟨θ, hθ, z, hz, rfl⟩
    have := pi_pos
    refine ⟨⟨(), 2⟩, ?_, 3 * θ / (2 * π) - 2, ⟨?_, ?_⟩,
      congrArg _ (Sigma.ext rfl (heq_of_eq (Subtype.ext ?_)))⟩
    · rintro ⟨⟨⟩, k⟩ hk
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at k
      fin_cases k
      · exact absurd hk zero_ne_one
      · exact absurd hk zero_ne_one
      · rfl
    · rw [sub_nonneg, le_div_iff₀ (by positivity)]
      linarith [hθ.1]
    · rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
      linarith [hθ.2]
    · rw [hz]
      change _ = (Circle.exp (2 * π * (((2 : ℕ) + (3 * θ / (2 * π) - 2)) / (3 : ℕ))) : ℂ)
      congr 2
      push_cast
      field_simp
      ring

end Published2.PolygonalPresentation.Tests
