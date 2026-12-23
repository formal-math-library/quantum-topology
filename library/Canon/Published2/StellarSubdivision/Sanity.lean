/-
Tests for `Canon.Published2.StellarSubdivision`.
-/
import Canon.Published2.GluingPattern.Stellar
import Canon.Published2.StellarSubdivision

/-!
# Tests for the stellar subdivisions of a gluing of tetrahedra

The new tetrahedra are placed in the old ones: the new vertices are the centres of the tetrahedra
and of the faces.  Glued points of the subdivision lie at the same point of the glued space, and
every point of it is reached.  Inside a tetrahedron the cone subdivision is the pattern of the 1-4
move, and at a face the face subdivision is the pattern of the stellar move.
-/

namespace Published2.StellarSubdivision.Sanity

variable {τ : Type*} (g : TetrahedralGluing τ)

/-- The place in a tetrahedron of a point of its part `a`, the cone from the centre over the face
`a`: the centre is the vertex `a` of this part. -/
noncomputable def conePlace (a : Fin 4) (x : stdSimplex ℝ (Fin 4)) : stdSimplex ℝ (Fin 4) :=
  ⟨fun c => x.1 a / 4 + if c = a then 0 else x.1 c, fun c => add_nonneg (by linarith [x.2.1 a])
    (by split_ifs <;> simp [x.2.1 c]), by
    have h := x.2.2
    simp only [Fin.sum_univ_four] at h ⊢
    fin_cases a <;> simp <;> linarith⟩

/-- The place of the vertices: the centre of the tetrahedron for the label `a`, and otherwise the
vertex with the same label. -/
theorem conePlace_vertex (a c d : Fin 4) :
    (conePlace a ⟨Pi.single c 1, single_mem_stdSimplex ℝ c⟩).1 d =
      if c = a then 1 / 4 else Pi.single (M := fun _ => ℝ) c 1 d := by
  simp only [conePlace, Pi.single_apply]
  by_cases h : c = a
  · simp [h]
  · by_cases hd : d = a
    · simp [h, hd, Ne.symm h]
    · simp [h, hd, Ne.symm h]

/-- Glued points of the cone subdivision lie at the same point of the glued space. -/
theorem conePlace_glued {x y : Σ _ : τ × Fin 4, stdSimplex ℝ (Fin 4)}
    (h : (coneSubdivision g).Glued x y) :
    (Quot.mk _ ⟨x.1.1, conePlace x.1.2 x.2⟩ : g.space) =
      Quot.mk _ ⟨y.1.1, conePlace y.1.2 y.2⟩ := by
  obtain ⟨⟨t, a⟩, x⟩ := x
  obtain ⟨⟨t', a'⟩, y⟩ := y
  obtain ⟨l, hl : x.1 l = 0, hp, hy⟩ := h
  change ∀ c, y.1 _ = x.1 c at hy
  by_cases h : l = a
  · subst h
    simp only [coneSubdivision, if_true] at hp hy
    have hp' : g.partner (t, l) = (t', a') := hp
    have hw : g.vertexMap (t, l) l = a' := (g.vertexMap_self (t, l)).trans (congrArg Prod.snd hp')
    have hy' : y.1 a' = 0 := by rw [← hw, hy, hl]
    have hx : conePlace l x = x := Subtype.ext (funext fun c => by
      by_cases h : c = l <;> simp [conePlace, h, hl])
    have hy'' : conePlace a' y = y := Subtype.ext (funext fun c => by
      by_cases h : c = a' <;> simp [conePlace, h, hy'])
    dsimp only
    rw [hx, hy'']
    exact Quot.sound ⟨l, hl, congrArg Prod.fst hp', hy⟩
  · simp only [coneSubdivision, h, if_false, Prod.mk.injEq] at hp hy
    obtain ⟨rfl, rfl⟩ := hp
    have h₁ : y.1 l = x.1 a := by simpa using hy a
    have h₂ : y.1 a = 0 := by simpa [hl] using hy l
    have : conePlace a x = conePlace l y := Subtype.ext (funext fun c => by
      by_cases hc : c = a
      · simp [conePlace, hc, h₁, h₂]
      by_cases hc' : c = l
      · simp [conePlace, hc', h₁, hl]
      · have := hy c
        rw [Equiv.swap_apply_of_ne_of_ne hc hc'] at this
        simp [conePlace, hc, hc', h₁, this])
    dsimp only
    rw [this]

/-- Every point of the glued space is the place of a point of the subdivision. -/
theorem exists_conePlace (y : stdSimplex ℝ (Fin 4)) : ∃ a x, conePlace a x = y := by
  obtain ⟨a, ha⟩ := Finite.exists_min y.1
  have h := y.2.2
  refine ⟨a, ⟨fun c => if c = a then 4 * y.1 a else y.1 c - y.1 a, fun c => ?_, ?_⟩, ?_⟩
  · dsimp only
    split_ifs
    · linarith [y.2.1 a]
    · linarith [ha c]
  · simp only [Fin.sum_univ_four] at h ⊢
    fin_cases a <;> simp <;> linarith
  · refine Subtype.ext (funext fun c => ?_)
    by_cases hc : c = a <;> simp [conePlace, hc]

/-- The cone subdivision joins the parts of a tetrahedron in the way of the pattern of the 1-4 move.
-/
theorem coneSubdivision_contains (t : τ) {f f' : Fin 4 × Fin 4}
    (h : GluingPattern.coneTetrahedra.partner (.inl f) = .inl f') :
    (coneSubdivision g).partner ((t, f.1), f.2) = ((t, f'.1), f'.2) ∧
      (coneSubdivision g).vertexMap ((t, f.1), f.2) =
        GluingPattern.coneTetrahedra.vertexMap (.inl f) := by
  obtain ⟨a, l⟩ := f
  by_cases hl : l = a
  · simp [GluingPattern.coneTetrahedra, hl] at h
  · simp only [GluingPattern.coneTetrahedra, hl, if_false, Sum.inl.injEq] at h ⊢
    subst h
    simp [coneSubdivision, hl]

/-- The gluings inside a tetrahedron keep its centre, which has the label `a` in the part `a`. -/
theorem coneSubdivision_centre {τ : Type} (g : TetrahedralGluing τ) (t : τ) {a l : Fin 4}
    (h : l ≠ a) : (coneSubdivision g).vertexMap ((t, a), l) a = l := by
  simp [coneSubdivision, h]

/-- The place in a tetrahedron of a point of its part `(a, b)`: the vertex `a` of this part is the
centre of the tetrahedron and the vertex `b` is the centre of the face `a`. -/
noncomputable def facePlace (p : {p : Fin 4 × Fin 4 // p.1 ≠ p.2}) (x : stdSimplex ℝ (Fin 4)) :
    stdSimplex ℝ (Fin 4) :=
  ⟨fun c => x.1 p.1.1 / 4 + if c = p.1.1 then 0 else x.1 p.1.2 / 3 + if c = p.1.2 then 0 else x.1 c,
    fun c => by
      have h₁ := x.2.1 p.1.1
      have h₂ := x.2.1 p.1.2
      have h₃ := x.2.1 c
      dsimp only
      split_ifs <;> linarith, by
    obtain ⟨⟨a, b⟩, hab⟩ := p
    have h := x.2.2
    simp only [Fin.sum_univ_four] at h ⊢
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | (simp; linarith)⟩

/-- The place of the vertices: the centre of the tetrahedron for the label `a`, the centre of the
face `a` for the label `b`, and otherwise the vertex with the same label. -/
theorem facePlace_vertex {a b : Fin 4} (h : a ≠ b) (c d : Fin 4) :
    (facePlace ⟨(a, b), h⟩ ⟨Pi.single c 1, single_mem_stdSimplex ℝ c⟩).1 d =
      if c = a then 1 / 4 else if c = b then if d = a then 0 else 1 / 3
        else Pi.single (M := fun _ => ℝ) c 1 d := by
  simp only [facePlace, Pi.single_apply]
  by_cases ha : c = a
  · simp +contextual [ha, h.symm]
  by_cases hb : c = b
  · simp only [hb, h.symm, if_false, if_true]
    split_ifs <;> simp_all
  · rcases eq_or_ne d c with rfl | hd
    · simp [ha, hb, Ne.symm ha, Ne.symm hb]
    · simp [ha, hb, hd, Ne.symm ha, Ne.symm hb]

/-- Glued points of the face subdivision lie at the same point of the glued space. -/
theorem facePlace_glued {x y : Σ _ : τ × {p : Fin 4 × Fin 4 // p.1 ≠ p.2}, stdSimplex ℝ (Fin 4)}
    (h : (faceSubdivision g).Glued x y) :
    (Quot.mk _ ⟨x.1.1, facePlace x.1.2 x.2⟩ : g.space) =
      Quot.mk _ ⟨y.1.1, facePlace y.1.2 y.2⟩ := by
  obtain ⟨⟨t, ⟨⟨a, b⟩, hab : a ≠ b⟩⟩, x⟩ := x
  obtain ⟨⟨t', p'⟩, y⟩ := y
  obtain ⟨l, hl : x.1 l = 0, hp, hy⟩ := h
  change ∀ c, y.1 _ = x.1 c at hy
  by_cases ha : l = a
  · subst ha
    simp only [faceSubdivision, dite_true, if_true, Prod.mk.injEq] at hp hy
    obtain ⟨rfl, rfl⟩ := hp
    refine Quot.sound ⟨l, ?_, rfl, fun c => ?_⟩
    · change (facePlace _ x).1 l = 0
      simp [facePlace, hl]
    · change (facePlace _ y).1 _ = (facePlace _ x).1 c
      simp [facePlace, hy, hl]
  by_cases hb : l = b
  · subst hb
    simp only [faceSubdivision, ha, if_true, if_false, dite_false, Prod.mk.injEq] at hp hy
    obtain ⟨rfl, rfl⟩ := hp
    have h₁ : y.1 l = x.1 a := by simpa using hy a
    have h₂ : y.1 a = 0 := by simpa [hl] using hy l
    have : facePlace ⟨(a, l), hab⟩ x = facePlace ⟨(l, a), hab.symm⟩ y := by
      refine Subtype.ext (funext fun c => ?_)
      by_cases hc : c = a
      · simp [facePlace, hc, h₁, h₂, hab]
      by_cases hc' : c = l
      · simp [facePlace, hc', h₁, hl, ha]
      · have := hy c
        rw [Equiv.swap_apply_of_ne_of_ne hc hc'] at this
        simp [facePlace, hc, hc', h₁, h₂, hl, this]
    exact congrArg (fun z => (Quot.mk _ ⟨t, z⟩ : g.space)) this
  · simp only [faceSubdivision, ha, hb, if_false, dite_false, Prod.mk.injEq] at hp hy
    obtain ⟨rfl, rfl⟩ := hp
    have h₁ : y.1 l = x.1 b := by simpa using hy b
    have h₂ : y.1 b = 0 := by simpa [hl] using hy l
    have h₃ : y.1 a = x.1 a := by simpa [Equiv.swap_apply_of_ne_of_ne hab (Ne.symm ha)] using hy a
    have : facePlace ⟨(a, b), hab⟩ x = facePlace ⟨(a, l), Ne.symm ha⟩ y := by
      refine Subtype.ext (funext fun c => ?_)
      by_cases hc : c = b
      · simp [facePlace, hc, h₁, h₂, h₃, hab.symm, Ne.symm hb]
      by_cases hc' : c = l
      · simp [facePlace, hc', h₁, h₃, hl, ha, hb]
      · have := hy c
        rw [Equiv.swap_apply_of_ne_of_ne hc hc'] at this
        simp [facePlace, hc, hc', h₁, h₃, this]
    exact congrArg (fun z => (Quot.mk _ ⟨t, z⟩ : g.space)) this

/-- The gluings inside the cone over the face `a` keep the centre of the tetrahedron, which has the
label `a`. -/
theorem faceSubdivision_centre {τ : Type} (g : TetrahedralGluing τ) (t : τ) {a b l : Fin 4}
    (h : a ≠ b) (ha : l ≠ a) (hb : l ≠ b) :
    (faceSubdivision g).vertexMap ((t, ⟨(a, b), h⟩), l) a = a := by
  simp [faceSubdivision, ha, hb, Equiv.swap_apply_of_ne_of_ne h (Ne.symm ha)]

/-- Every point of the glued space is the place of a point of the face subdivision. -/
theorem exists_facePlace (y : stdSimplex ℝ (Fin 4)) : ∃ p x, facePlace p x = y := by
  obtain ⟨a, ha⟩ := Finite.exists_min y.1
  have : Nonempty {c // c ≠ a} := let ⟨c, hc⟩ := exists_ne a; ⟨⟨c, hc⟩⟩
  obtain ⟨⟨b, hb⟩, hb'⟩ := Finite.exists_min fun c : {c // c ≠ a} => y.1 c
  replace hb' : ∀ c, c ≠ a → y.1 b ≤ y.1 c := fun c hc => hb' ⟨c, hc⟩
  have h := y.2.2
  refine ⟨⟨(a, b), Ne.symm hb⟩, ⟨fun c => if c = a then 4 * y.1 a else if c = b then
    3 * (y.1 b - y.1 a) else y.1 c - y.1 b, fun c => ?_, ?_⟩, ?_⟩
  · dsimp only
    split_ifs with h₁ h₂
    · linarith [y.2.1 a]
    · linarith [ha b]
    · linarith [hb' c h₁]
  · simp only [Fin.sum_univ_four] at h ⊢
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hb | (simp; linarith)
  · refine Subtype.ext (funext fun c => ?_)
    by_cases hc : c = a
    · simp [facePlace, hc]
    by_cases hc' : c = b <;> simp [facePlace, hc, hc', hb]

/-- The numbers of tetrahedra: four times and twelve times as many as before. -/
theorem card_tetrahedra : Nat.card (τ × Fin 4) = 4 * Nat.card τ ∧
    Nat.card (τ × {p : Fin 4 × Fin 4 // p.1 ≠ p.2}) = 12 * Nat.card τ := by
  have : Fintype.card {p : Fin 4 × Fin 4 // p.1 ≠ p.2} = 12 := by decide
  rw [Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card (α := Fin 4),
    Nat.card_eq_fintype_card (α := {p : Fin 4 × Fin 4 // p.1 ≠ p.2}), this, Fintype.card_fin]
  exact ⟨mul_comm _ _, mul_comm _ _⟩

end Published2.StellarSubdivision.Sanity
