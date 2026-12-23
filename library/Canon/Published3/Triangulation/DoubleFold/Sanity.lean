import Canon.Lemmas.Links3.Triangulation.SpaceDouble
import Canon.Published3.Triangulation.DoubleFold

/-!
# Folding the double of a triangulation: tests

The two copies of the space of a gluing cover its double, and they meet exactly in the points of the
free faces. Folding the double together undoes the inclusion of both copies. So the space of the
double is the double of the space of the gluing.
-/

namespace Published3.DoubleFoldSanity

variable {n : ℕ} (G : PartialGluing n)

/-- The union of the free faces in the space of a gluing. -/
def freePart : Set G.space :=
  {x | ∃ (t : Fin n) (p : stdSimplex ℝ (Fin 4)) (a : Fin 4),
    G.pairing (t, a) = none ∧ (p : Fin 4 → ℝ) a = 0 ∧ x = Quot.mk _ ⟨t, p⟩}

/-- Folding undoes the inclusion of either copy. -/
theorem fold_inclusion (i : Bool) (x : G.space) : doubleFold G (doubleInclusion G i x) = x := by
  induction x using Quot.ind
  rfl

/-- The double is covered by the two copies: a point is determined, up to the copy, by its image
under the folding map. -/
theorem exists_eq_inclusion (y : (doubledGluing G).space) :
    ∃ i, y = doubleInclusion G i (doubleFold G y) := by
  induction y using Quot.ind with
  | mk y => exact ⟨y.1.2, rfl⟩

/-- The copy `i` of a corner of the tetrahedron `t` is that corner of the tetrahedron `(t, i)`. -/
theorem inclusion_corner (i : Bool) (t : Fin n) (a : Fin 4) :
    doubleInclusion G i (Quot.mk _ ⟨t, Pi.single a 1, single_mem_stdSimplex ℝ a⟩) =
      (doubledGluing G).vertex (t, i) a :=
  rfl

/-- The copies in which a point of the double lies. -/
def copies : (doubledGluing G).space → Set Bool :=
  Quot.lift (fun y => {i | y.1.2 = i ∨ Quot.mk _ ⟨y.1.1, y.2⟩ ∈ freePart G}) (by
    rintro ⟨⟨t, i⟩, x⟩ ⟨⟨u, j⟩, y⟩ ⟨a, hx, hu, hy⟩
    obtain h | ⟨⟨g, σ⟩, h⟩ := (G.pairing (t, a)).eq_none_or_eq_some
    · have e := doubledPairing_of_none G h i
      simp only [doubledGluing, e, Equiv.Perm.coe_one, id_eq, Prod.mk.injEq] at hu hy
      obtain ⟨rfl, -⟩ := hu
      rw [show y = x from Subtype.ext (funext hy)]
      have : Quot.mk _ ⟨t, x⟩ ∈ freePart G := ⟨t, x, a, h, hx, rfl⟩
      simp only [this, or_true]
    · have e := doubledPairing_of_some G h i
      simp only [doubledGluing, e, Prod.mk.injEq] at hu hy
      simp only [hu.2, show Quot.mk G.Glued ⟨t, x⟩ = Quot.mk G.Glued ⟨u, y⟩ from
        Quot.sound ⟨a, g, σ, h, hx, hu.1, hy⟩])

/-- The two copies meet exactly in the points of the free faces, and there by the identity. -/
theorem inclusion_eq_inclusion_iff (x y : G.space) :
    doubleInclusion G false x = doubleInclusion G true y ↔ x = y ∧ x ∈ freePart G := by
  constructor
  · intro h
    obtain rfl : x = y := by
      rw [← fold_inclusion G false x, h, fold_inclusion]
    refine ⟨rfl, ?_⟩
    induction x using Quot.ind with
    | mk x =>
      have : (false = true ∨ Quot.mk _ x ∈ freePart G) = (true = true ∨ Quot.mk _ x ∈ freePart G) :=
        congrArg (true ∈ copies G ·) h
      simp only [Bool.false_eq_true, false_or, true_or, eq_iff_iff, iff_true] at this
      exact this
  · rintro ⟨rfl, t, p, a, h, hp, rfl⟩
    have e := doubledPairing_of_none G h false
    exact Quot.sound ⟨a, hp, by simp only [doubledGluing, e, Bool.not_false],
      fun c => by simp only [doubledGluing, e, Equiv.Perm.coe_one, id_eq]⟩

/-- The space of the double of a gluing is the double of its space, and the foldings agree. -/
theorem exists_homeomorph_double :
    ∃ e : Published2.SpaceDouble (doubleSeam G) ≃ₜ (doubledGluing G).space,
      (∀ x, e (.inl _ x) = doubleInclusion G false x) ∧
        (∀ x, e (.inr _ x) = doubleInclusion G true x) ∧
          ∀ p, doubleFold G (e p) = Published2.SpaceDouble.fold _ p :=
  exists_homeomorph_spaceDouble G

end Published3.DoubleFoldSanity
