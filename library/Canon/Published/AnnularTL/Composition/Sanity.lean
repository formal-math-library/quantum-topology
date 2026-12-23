/-
Tests of the annular Temperley–Lieb tangles and of their composition.
-/
import Canon.Published.AnnularTL.Composition
import Canon.PlanarAlgebra.AnnularTL.Affine
import Canon.PlanarAlgebra.AnnularTL.Compose.Sanity
import Canon.Lemmas.Checks.AnnularTL.Dimension

/-!
# Tests of the annular Temperley–Lieb tangles and of their composition

The tangles all of whose inner points are joined to the outer circle are as many as Jones counts, and
the closed curves around the hole make the number of all tangles infinite. The rotation of `2 k`
points has order `k`: a whole turn is the identity, and the smaller turns are not.

Two tangles compose to one tangle with a power of `δ`. The composition is associative and has the
radial tangles as identities, so that `ATL(δ)` is a category. A circle that bounds a disc is worth
`δ`, and one around the hole stays. A representation turns composites into composites of operators.
The endomorphisms of an object are the affine Temperley–Lieb algebra up to whole turns.
-/

namespace Published.AnnularTL.CompSanity

open Sum _root_.AnnularTL _root_.AnnularTL.DiagramSanity

variable {w x y z : ShadedObj} {k : ℕ+}

/-! ### Tangles -/

/-- Two diagrams show the same tangle exactly when they differ by whole turns. -/
theorem mk_eq_mk {D D' : ShadedDiagram x y} :
    Tangle.mk D = Tangle.mk D' ↔ D.1.LooselyEquivalent D'.1 :=
  Quotient.eq (r := wholeTurns x y)

/-- A whole turn is the identity: the rotation of two marked points by two is the radial tangle. -/
theorem mk_rho_one : Tangle.mk (ShadedDiagram.rho 1) =
    Tangle.mk (x := .marked 1) ⟨Diagram.id _, Diagram.isShaded_id _⟩ := by
  refine mk_eq_mk.2 ?_
  have h := Diagram.rotation_looselyEquivalent (n := 2) (a := 2) (b := 0) (by decide)
  rwa [Diagram.rotation_zero] at h

/-- **The number of tangles** from `2 k` to `2 m` points all of whose inner points are joined to the
outer circle is `k * (2 m).choose (m - k)`. -/
theorem ncard_through {j : ℕ} (hx : x.weight = k + j) :
    {T : Tangle (.marked k) x | ∃ D, Tangle.mk D = T ∧ D.1.throughCount = 2 * (k : ℕ)}.ncard =
      k * x.size.choose j := by
  rw [← Checks.AnnularDimension.card_throughDiagram hx, ← Nat.card_coe_set_eq]
  refine (Nat.card_congr (Equiv.ofBijective
    (Quot.lift (fun D => ⟨Tangle.mk D.1, D.1, rfl, D.2⟩) fun D D' h =>
      Subtype.ext (mk_eq_mk.2 h)) ⟨?_, ?_⟩)).symm
  · rintro ⟨D⟩ ⟨D'⟩ h
    exact Quot.sound (mk_eq_mk.1 (congrArg Subtype.val h))
  · rintro ⟨_, D, rfl, hD⟩
    exact ⟨Quot.mk _ ⟨D, hD⟩, rfl⟩

/-- There is a diagram from the empty boundary to every other. -/
theorem nonempty_diagram (x : ShadedObj) : Nonempty (ShadedDiagram (.empty false) x) := by
  by_contra h
  have : IsEmpty (ShadedDiagram (Invariant.loop 1).base x) := not_nonempty_iff.1 h
  have h' := Checks.AnnularDimension.finrank_loop 1 x
  rw [Module.finrank_zero_of_subsingleton] at h'
  exact (Nat.choose_pos (Nat.le_mul_of_pos_left _ two_pos)).ne h'

/-- The reflection of `C`, around it `e` curves around the hole, and around them `C`. -/
def around {n : ℕ} (C : Diagram 0 n) (e : ℕ) : Diagram n n :=
  C.comp ((Diagram.concentric e).comp C.adjoint)

/-- The number of closed curves of this diagram. -/
theorem loops_around {n : ℕ} (C : Diagram 0 n) (e : ℕ) :
    (around C e).loops = C.loops + e + C.loops := by
  simp [around, Diagram.comp, Gluing.essentialCircles, Diagram.concentric, Diagram.adjoint]

/-- **The closed curves around the hole make the number of tangles infinite.** -/
theorem infinite_tangle (x : ShadedObj) : Infinite (Tangle x x) := by
  obtain ⟨C⟩ := nonempty_diagram x
  have h (e : ℕ) : (around (n := x.size) C.1 (2 * e)).IsShaded x x := by
    have := Diagram.isShaded_concentric false (2 * e)
    rw [if_pos (Nat.mul_mod_right 2 e)] at this
    exact C.2.comp (this.comp C.2.adjoint)
  refine Infinite.of_injective (fun e : ℕ => Tangle.mk ⟨_, h e⟩) fun e e' he => ?_
  obtain ⟨c, hc⟩ := mk_eq_mk.1 he
  have hl := (loops_around C.1 (2 * e)).symm.trans
    ((congrArg Diagram.loops hc).trans (loops_around C.1 (2 * e')))
  omega

/-! ### Composition -/

/-- The tangle with radial curves. -/
def radial (x : ShadedObj) : Tangle x x :=
  .mk ⟨Diagram.id x.size, Diagram.isShaded_id x⟩

/-- The curve of the cup passes over the odd intervals. -/
theorem even_of_exposed_cup {j : ℤ} (h : cup.OuterGapExposed j) : j % 2 = 0 := by
  by_contra hj
  exact h (j / 2, 0) (j / 2, 1) rfl (by simp [Point.pos]; omega)

/-- The curve of the cap turned by one point passes over the even intervals. -/
theorem odd_of_exposed_cap {i : ℤ} (h : (cup.adjoint.shiftInner 1).InnerGapExposed i) :
    i % 2 ≠ 0 := by
  intro hi
  refine h (i / 2 - 1, 1) (i / 2, 0) ?_ (by simp [Point.pos]; omega)
  have := (cup.adjoint.shiftInner 1).arc_translate (i / 2 - 1) (inl (0, 1))
  rw [shiftInner_cap_arc.1] at this
  simpa [Boundary.translate, Point.translate] using this

/-- The cup on two points, the region next to the hole being unshaded. -/
def cupHom : ShadedDiagram (.empty false) (.marked 1) :=
  ⟨(cup : Diagram 0 2), fun a => (a.2 : Fin 0).elim0, fun _ i j _ hj => by
    simp [ShadedObj.gapShade, even_of_exposed_cup hj, cup]⟩

/-- The cap turned by one point, the outer region being shaded. -/
def capHom : ShadedDiagram (.marked 1) (.empty true) :=
  ⟨(cup.adjoint.shiftInner 1 : Diagram 2 0), fun a b => (b.2 : Fin 0).elim0, fun _ i j hi _ => by
    simp [ShadedObj.gapShade, odd_of_exposed_cap hi, cup, Diagram.adjoint, Diagram.shiftInner]⟩

/-- Annular diagrams without end points that have as many closed curves are equal. -/
theorem eq_of_loops {D D' : Diagram 0 0} (h : D.loops = D'.loops) : D = D' :=
  Diagram.ext (funext fun x => by rcases x with x | x <;> exact x.2.elim0) h

section Ring

variable {R : Type*} [CommRing R]

/-- The composite of multiples of two tangles. -/
theorem comp_single (δ c d : R) (E : ShadedDiagram y z) (D : ShadedDiagram x y) :
    comp δ (Finsupp.single (.mk E) c) (Finsupp.single (.mk D) d) =
      Finsupp.single (.mk ⟨E.1.comp D.1, E.2.comp D.2⟩) (c * d * δ ^ E.1.circles D.1) := by
  rw [comp, Finsupp.linearCombination_single, LinearMap.smul_apply,
    Finsupp.linearCombination_single, smul_smul]
  exact Finsupp.smul_single _ _ _

/-- The composition is associative. -/
theorem comp_assoc (δ : R) (a : Tangle y z →₀ R) (b : Tangle x y →₀ R) (c : Tangle w x →₀ R) :
    comp δ (comp δ a b) c = comp δ a (comp δ b c) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a a' h h' => simp [h, h']
  | single F r =>
    induction b using Finsupp.induction_linear with
    | zero => simp
    | add b b' h h' => simp [h, h']
    | single E s =>
      induction c using Finsupp.induction_linear with
      | zero => simp
      | add c c' h h' => simp [h, h']
      | single D t =>
        obtain ⟨F, rfl⟩ := F.exists_mk
        obtain ⟨E, rfl⟩ := E.exists_mk
        obtain ⟨D, rfl⟩ := D.exists_mk
        simp only [comp_single, Diagram.comp_assoc]
        congr 1
        have h := Diagram.circles_assoc F.1 E.1 D.1
        calc r * s * δ ^ F.1.circles E.1 * t * δ ^ (F.1.comp E.1).circles D.1
            = r * s * t * δ ^ (F.1.circles E.1 + (F.1.comp E.1).circles D.1) := by ring
          _ = r * (s * t * δ ^ E.1.circles D.1) * δ ^ F.1.circles (E.1.comp D.1) := by
            rw [← h]; ring

/-- The radial tangles are the identities. -/
theorem radial_comp (δ : R) (a : Tangle x y →₀ R) :
    comp δ (Finsupp.single (radial y) 1) a = a ∧ comp δ a (Finsupp.single (radial x) 1) = a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a a' h h' => simp [h, h']
  | single D r =>
    obtain ⟨D, rfl⟩ := D.exists_mk
    simp [radial, comp_single, Diagram.id_comp, Diagram.comp_id, Diagram.circles_id_left,
      Diagram.circles_id_right]

/-- A rotation is the radial diagram up to whole turns exactly when it is a number of whole turns. -/
theorem rotation_looselyEquivalent_id_iff {n : ℕ} (hn : 0 < n) {a : ℤ} :
    (Diagram.rotation n a).LooselyEquivalent (Diagram.id n) ↔ (n : ℤ) ∣ a := by
  constructor
  · rintro ⟨c, hc⟩
    have h : (Diagram.rotation n (a + c * n)).arc (inl (0, ⟨0, hn⟩)) = inr (0, ⟨0, hn⟩) := by
      rw [Diagram.rotation, ← Diagram.shiftInner_shiftInner]
      exact congrFun (congrArg Diagram.arc hc) _
    rw [Diagram.rotation_arc_inl] at h
    have h' := congrArg Point.pos (inr_injective h)
    rw [Point.pos_shift, add_eq_left] at h'
    exact ⟨-c, by linarith⟩
  · intro h
    have := Diagram.rotation_looselyEquivalent (n := n) (a := a) (b := 0) (by simpa using h)
    rwa [Diagram.rotation_zero] at this

/-- The powers of the rotation are the rotations by multiples of two points. -/
theorem exists_rho_pow (δ : R) (k : ℕ+) (j : ℕ) :
    ∃ D : ShadedDiagram (.marked k) (.marked k), D.1 = Diagram.rotation (2 * k) (2 * j) ∧
      ((comp δ (Finsupp.single (.mk (ShadedDiagram.rho k)) 1) :
        Module.End R (Tangle (.marked k) (.marked k) →₀ R)) ^ j) (Finsupp.single (radial _) 1) =
          Finsupp.single (.mk D) 1 := by
  induction j with
  | zero => exact ⟨_, Diagram.rotation_zero.symm, rfl⟩
  | succ j ih =>
    obtain ⟨⟨_, hD⟩, rfl, h⟩ := ih
    have h' := Diagram.rotation_comp_rotation (n := 2 * k) (2 * j) 2
    refine ⟨⟨_, (ShadedDiagram.rho k).2.comp hD⟩, h'.1.trans ?_, ?_⟩
    · rw [Nat.cast_succ, mul_add, mul_one, add_comm]
    · rw [pow_succ', Module.End.mul_apply, h, comp_single]
      exact congrArg _ ((congrArg (fun m => 1 * 1 * δ ^ m) h'.2).trans (by simp))

/-- **The rotation of `2 k` points has order `k`.** -/
theorem rho_pow_eq_iff [Nontrivial R] (δ : R) (k : ℕ+) (j : ℕ) :
    ((comp δ (Finsupp.single (.mk (ShadedDiagram.rho k)) 1) :
        Module.End R (Tangle (.marked k) (.marked k) →₀ R)) ^ j) (Finsupp.single (radial _) 1) =
      Finsupp.single (radial _) 1 ↔ (k : ℕ) ∣ j := by
  obtain ⟨D, hD, h⟩ := exists_rho_pow δ k j
  have h' := rotation_looselyEquivalent_id_iff (Nat.mul_pos two_pos k.pos) (a := 2 * j)
  rw [← hD] at h'
  rw [h, (Finsupp.single_left_injective one_ne_zero).eq_iff, radial, mk_eq_mk]
  refine h'.trans ?_
  rw [Nat.cast_mul, Nat.cast_two, mul_dvd_mul_iff_left two_ne_zero, Int.natCast_dvd_natCast]

/-- A cup and its reflection close up to a circle that bounds a disc, which is worth `δ`. -/
theorem circle_bounds_disc (δ : R) :
    comp δ (Finsupp.single (.mk ⟨cupHom.1.adjoint, cupHom.2.adjoint⟩) 1)
      (Finsupp.single (.mk cupHom) 1) = Finsupp.single (radial (.empty false)) δ := by
  have h := ComposeSanity.circle_bounds_disc
  rw [comp_single]
  refine congrArg₂ _ (congrArg _ (Subtype.ext (eq_of_loops h.2))) ?_
  rw [show cupHom.1.adjoint.circles cupHom.1 = 1 from h.1]
  ring

/-- The cup and the cap turned by one point close up to a curve around the hole, which stays and gives
no factor. -/
theorem circle_around_hole (δ : R) :
    comp δ (Finsupp.single (.mk capHom) 1) (Finsupp.single (.mk cupHom) 1) =
      Finsupp.single (.mk (ShadedDiagram.singleLoop false)) 1 := by
  have h := ComposeSanity.circle_around_hole
  rw [comp_single]
  refine congrArg₂ _ (congrArg _ (Subtype.ext (eq_of_loops h.2))) ?_
  rw [show capHom.1.circles cupHom.1 = 0 from h.1]
  ring

end Ring

/-- Gluing may give `δ` times the identity of an object, for every value of `δ`. -/
theorem exists_comp_eq_single_id (δ : ℤ) :
    ∃ (E : Tangle (.marked 1) (.empty false)) (D : Tangle (.empty false) (.marked 1)),
      comp δ (Finsupp.single E 1) (Finsupp.single D 1) =
        Finsupp.single (.mk ⟨Diagram.id 0, Diagram.isShaded_id (.empty false)⟩) δ :=
  ⟨_, _, circle_bounds_disc δ⟩

/-- Two curves around the hole, one after the other, are two curves with no factor. -/
theorem comp_singleLoop (δ : ℤ) :
    comp δ (Finsupp.single (.mk (ShadedDiagram.singleLoop true)) 1)
        (Finsupp.single (.mk (ShadedDiagram.singleLoop false)) 1) =
      Finsupp.single (.mk (ShadedDiagram.doubleLoop false)) 1 := by
  have h := ComposeSanity.loops_concentric 1 1
  rw [comp_single]
  refine congrArg₂ _ (congrArg _ (Subtype.ext (eq_of_loops h.1))) ?_
  rw [show (ShadedDiagram.singleLoop true).1.circles (ShadedDiagram.singleLoop false).1 = 0 from h.2]
  ring

/-- The operator of a tangle in a representation of the annular category. -/
noncomputable def operator {δ : ℝ} (V : ShadedRep δ) (T : Tangle x y) : V.space x →L[ℂ] V.space y :=
  Quotient.lift V.map (fun D D' => V.map_eq_of_looselyEquivalent D D') T

/-- A representation of the annular category takes the composite of two combinations of tangles to
the composite of their operators. -/
theorem linearCombination_operator_comp {δ : ℝ} (V : ShadedRep δ) (a : Tangle y z →₀ ℂ)
    (b : Tangle x y →₀ ℂ) : Finsupp.linearCombination ℂ (operator V) (comp (δ : ℂ) a b) =
      (Finsupp.linearCombination ℂ (operator V) a).comp
        (Finsupp.linearCombination ℂ (operator V) b) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a a' h h' => simp [h, h', ContinuousLinearMap.add_comp]
  | single E r =>
    induction b using Finsupp.induction_linear with
    | zero => simp
    | add b b' h h' => simp_all [ContinuousLinearMap.comp_add]
    | single D s =>
      obtain ⟨E, rfl⟩ := E.exists_mk
      obtain ⟨D, rfl⟩ := D.exists_mk
      have h := V.map_comp E D (E.2.comp D.2)
      have hop {x y} (D : ShadedDiagram x y) : operator V (.mk D) = V.map D := rfl
      rw [comp_single, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
        Finsupp.linearCombination_single, ContinuousLinearMap.smul_comp,
        ContinuousLinearMap.comp_smul, hop, hop, hop, h, smul_smul, smul_smul, mul_assoc]

/-- The element of the affine Temperley–Lieb algebra that a combination of shaded diagrams is. -/
noncomputable def toAffineTL (δ : ℂ) (x : ShadedObj) :
    (ShadedDiagram x x →₀ ℂ) →ₗ[ℂ] AffineTL δ x.size :=
  Finsupp.linearCombination ℂ fun D => AffineTL.basisDiagram δ D.1

/-- **The endomorphisms of an object are the affine Temperley–Lieb algebra up to whole turns**: the
product of two combinations of shaded diagrams in that algebra is such a combination, and its tangles
are the composite of theirs. -/
theorem exists_toAffineTL_eq_mul (δ : ℂ) (a b : ShadedDiagram x x →₀ ℂ) :
    ∃ c : ShadedDiagram x x →₀ ℂ, toAffineTL δ x c = toAffineTL δ x a * toAffineTL δ x b ∧
      c.mapDomain .mk = comp δ (a.mapDomain .mk) (b.mapDomain .mk) := by
  induction a using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add a a' h h' =>
    obtain ⟨c, h1, h2⟩ := h
    obtain ⟨c', h1', h2'⟩ := h'
    exact ⟨c + c', by rw [map_add, map_add, add_mul, h1, h1'],
      by simp [Finsupp.mapDomain_add, h2, h2']⟩
  | single E r =>
    induction b using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add b b' h h' =>
      obtain ⟨c, h1, h2⟩ := h
      obtain ⟨c', h1', h2'⟩ := h'
      exact ⟨c + c', by rw [map_add, map_add, mul_add, h1, h1'],
        by simp [Finsupp.mapDomain_add, h2, h2']⟩
    | single D s =>
      refine ⟨Finsupp.single ⟨E.1.comp D.1, E.2.comp D.2⟩ (r * s * δ ^ E.1.circles D.1), ?_, ?_⟩
      · simp only [toAffineTL, Finsupp.linearCombination_single]
        rw [smul_mul_smul_comm, AffineTL.basisDiagram_mul, smul_smul]
      · simp only [Finsupp.mapDomain_single, comp_single]

end Published.AnnularTL.CompSanity
