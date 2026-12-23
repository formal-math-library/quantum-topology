import Canon.Skein.QuantumTrace.SimpleCurve

noncomputable section

open Set unitInterval CombinatorialTriangulation

namespace SimpleCurvePointWidening

/-- The ideal triangulation of the once-punctured torus by two triangles: both faces have the
sides `a, b, c` (edges `0, 1, 2`) in order; every edge is a side of each face once. -/
def torusΔ : CombinatorialTriangulation where
  Edge := Fin 3
  Face := Fin 2
  side _ i := i
  card_side e := by
    rw [Nat.card_eq_fintype_card]
    revert e
    decide

/-- A point of the disjoint union of the two faces, each a standard triangle without vertices. -/
abbrev Pt : Type := Σ _ : torusΔ.Face, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1}

/-- The gluing relation: the side `i` of one face at `t` is glued to a different side `j`
at `1 - t` when both carry one edge. -/
def Glue (x y : Pt) : Prop :=
  ∃ f g i j t, (f, i) ≠ (g, j) ∧ torusΔ.side f i = torusΔ.side g j ∧ x.1 = f ∧
    x.2.1 = triangleEdge i t ∧ y.1 = g ∧ y.2.1 = triangleEdge j (σ t)

/-- The once-punctured torus: the two faces glued, with the quotient topology. -/
abbrev Surface : Type := Quot Glue

/-- The ideal triangulation of the surface by `torusΔ`: the quotient map itself. -/
def realization : torusΔ.IdealRealization Surface where
  toFun := ⟨Quot.mk _, continuous_quot_mk⟩
  isQuotientMap := isQuotientMap_quot_mk
  apply_eq_iff _ _ := ⟨Quot.eqvGen_exact, Quot.eqvGen_sound⟩

/-- The barycentre `(1/3, 1/3, 1/3)` of face `0`, a point of the open face. -/
def bary : Pt :=
  ⟨(0 : Fin 2), ⟨⟨fun _ => 1 / 3, fun _ => by norm_num, by simp⟩, fun _ => by norm_num⟩⟩

/-- The point of the surface at the barycentre of face `0`. -/
def point : Surface := Quot.mk _ bary

/-- A point of a side of the triangle has a zero barycentric coordinate (the one opposite). -/
theorem not_forall_pos_triangleEdge (i : Fin 3) (t : I) : ¬∀ j, 0 < (triangleEdge i t).1 j := by
  intro h
  have := h (i + 2)
  fin_cases i <;>
    simp only [triangleEdge, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, zero_add,
      Fin.reduceAdd, ContinuousMap.coe_mk, Pi.add_apply, Pi.smul_apply, ne_eq, Fin.reduceEq,
      zero_ne_one, one_ne_zero, not_false_eq_true, Pi.single_eq_of_ne, smul_eq_mul, mul_zero,
      add_zero, lt_self_iff_false] at this

/-- The gluing identifies the barycentre with no other point: every glued point lies on a side,
and the barycentre has all three coordinates positive. -/
theorem eq_bary_of_eqvGen {a b : Pt} (h : Relation.EqvGen Glue a b) :
    (a = bary → b = bary) ∧ (b = bary → a = bary) := by
  have hb : ∀ j, 0 < (bary.2.1.1 j : ℝ) := fun _ => by
    simp only [bary]
    norm_num
  have hside : ∀ a b, Glue a b → a ≠ bary ∧ b ≠ bary := by
    rintro a b ⟨-, -, i, j, t, -, -, -, ha, -, hb'⟩
    refine ⟨fun h => ?_, fun h => ?_⟩
    · subst h
      exact not_forall_pos_triangleEdge i t (ha ▸ hb)
    · subst h
      exact not_forall_pos_triangleEdge j _ (hb' ▸ hb)
  induction h with
  | rel a b hab => exact ⟨fun h => ((hside a b hab).1 h).elim, fun h => ((hside a b hab).2 h).elim⟩
  | refl => exact ⟨id, id⟩
  | symm a b _ ih => exact ⟨ih.2, ih.1⟩
  | trans a b c _ _ ih₁ ih₂ => exact ⟨fun h => ih₂.1 (ih₁.1 h), fun h => ih₁.2 (ih₂.2 h)⟩

/-- The barycentre lies on no edge of the surface. -/
theorem point_not_mem_edge (e : torusΔ.Edge) : point ∉ realization.edge e := by
  rintro ⟨y, hy, i, t, -, hyt⟩
  have hyb : y = bary := ((eq_bary_of_eqvGen ((realization.apply_eq_iff y bary).1 hy)).2 rfl)
  have hb : ∀ j, 0 < (bary.2.1.1 j : ℝ) := fun _ => by
    simp only [bary]
    norm_num
  exact not_forall_pos_triangleEdge i t (hyt ▸ hyb ▸ hb)

/-- The trace of any crossing word of a moved point `h '' {x}` is `Tr 1 = 2` (the word can only be
empty): a loop onto a
point is constant, hence not injective on `[0, 1)`. -/
theorem crossingWordTrace_of_singleton {X : Type*} [TopologicalSpace X]
    {Δ : CombinatorialTriangulation} (T : Δ.IdealRealization X) (h : X ≃ₜ X) (x : X) {n : ℕ}
    (w : Fin n → Δ.Face × Fin 3 × Fin 3) (hw : T.IsCrossingWord (h '' {x}) w) :
    Δ.crossingWordTrace w = 2 := by
  rw [image_singleton] at hw
  rcases hw with ⟨rfl, -⟩ | ⟨γ, t, -, hinj, hr, -⟩
  · simp only [crossingWordTrace, Nat.succ_eq_add_one, Nat.reduceAdd, Int.reduceNeg,
      List.ofFn_zero, List.prod_nil, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat]
  · have half : (⟨1 / 2, by norm_num, by norm_num⟩ : I) ∈ Ico (0 : I) 1 :=
      ⟨show (0 : ℝ) ≤ 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩
    have zero : (0 : I) ∈ Ico (0 : I) 1 := ⟨le_rfl, show (0 : ℝ) < 1 by norm_num⟩
    have h0 : γ 0 ∈ ({h x} : Set X) := hr ▸ mem_range_self 0
    have h1 : γ ⟨1 / 2, by norm_num, by norm_num⟩ ∈ ({h x} : Set X) := hr ▸ mem_range_self _
    have := congrArg Subtype.val
      (hinj zero half ((mem_singleton_iff.1 h0).trans (mem_singleton_iff.1 h1).symm))
    norm_num at this

/-- A single point is no simple closed curve: an embedded circle has two distinct points. -/
theorem singleton_not_mem_simpleClosedCurves {X : Type*} [TopologicalSpace X] (x : X) :
    ({x} : Set X) ∉ simpleClosedCurves X := by
  rintro ⟨γ, hγ, hr⟩
  have h1 : γ 1 ∈ ({x} : Set X) := hr ▸ mem_range_self _
  have h2 : γ (Circle.exp Real.pi) ∈ ({x} : Set X) := hr ▸ mem_range_self _
  have := congrArg Subtype.val
    (hγ.injective ((mem_singleton_iff.1 h1).trans (mem_singleton_iff.1 h2).symm))
  rw [Circle.coe_exp, Complex.exp_pi_mul_I] at this
  norm_num at this

/-- qt-def-quantum-trace-function-t-of-a-simple-closed-curve-relative-t, wider than Hiatt: on the
once-punctured torus glued from two triangles, at `α = {x}` (`x` the barycentre of a face), the
empty word is a crossing word of `α` and `traceLaurent α = 2`, while `α` is no simple closed
curve, so `α ∉ Σ(S)`. Degenerate: a point, read on the empty word. -/
theorem traceLaurent_point_widening :
    realization.IsCrossingWord {point} (Fin.elim0 : Fin 0 → torusΔ.Face × Fin 3 × Fin 3) ∧
      realization.traceLaurent {point} = 2 ∧
      ({point} : Set Surface) ∉ simpleClosedCurves Surface := by
  have hw : realization.IsCrossingWord {point}
      (Fin.elim0 : Fin 0 → torusΔ.Face × Fin 3 × Fin 3) :=
    Or.inl ⟨rfl, fun e => disjoint_singleton_left.2 (point_not_mem_edge e)⟩
  have hex : ∃ (h : Surface ≃ₜ Surface) (n : ℕ) (w : Fin n → torusΔ.Face × Fin 3 × Fin 3),
      (Homeomorph.refl Surface).IsotopicB h ∧ realization.IsCrossingWord (h '' {point}) w :=
    ⟨Homeomorph.refl Surface, 0, Fin.elim0,
      ⟨.refl _, fun _ => (Homeomorph.refl Surface).isHomeomorph⟩,
      by rw [image_singleton]; exact hw⟩
  refine ⟨hw, ?_, singleton_not_mem_simpleClosedCurves point⟩
  rw [IdealRealization.traceLaurent, dif_pos hex]
  exact crossingWordTrace_of_singleton realization _ _ _
    hex.choose_spec.choose_spec.choose_spec.2

end SimpleCurvePointWidening
