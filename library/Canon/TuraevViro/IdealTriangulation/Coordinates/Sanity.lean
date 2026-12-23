/-
Tests of the barycentric coordinates in glued tetrahedra.
-/
import Canon.Lemmas.ComparisonTheorems.IdealTriangulation.Octants
import Canon.Lemmas.TuraevViro.GluedTetrahedra
import Canon.TuraevViro.IdealTriangulation.Coordinates

/-!
# Tests of the barycentric coordinates in glued tetrahedra

Four numbers are the coordinates of a point of a tetrahedron exactly when they are non-negative with
sum `1` and, at the vertices that are cut off, at most `2 / 3`; the point is then determined, and
every point of the space arises.  The space has the quotient topology.  Across a face the
coordinates are carried over by the gluing map.  A point inside a tetrahedron has no others.  For
the octants of the unit sphere they are the squares of the coordinates in `ℝ⁴`.
-/

namespace ComparisonTheorems.IdealTriangulation.CoordinatesSanity

open TuraevViro

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- Value. Four numbers are the coordinates of a point of the tetrahedron `t` exactly when they are
non-negative with sum `1` and at most `2 / 3` at the ideal vertices. -/
theorem exists_iff (t : T.Tet) (x : Fin 4 → ℝ) : (∃ p, HasCoordinates T t x p) ↔
    (∀ a, 0 ≤ x a) ∧ x 0 + x 1 + x 2 + x 3 = 1 ∧ ∀ a, T.ideal t a → x a ≤ 2 / 3 := by
  rw [← Fin.sum_univ_four]
  exact ⟨fun ⟨_, hx, _⟩ => ⟨hx.1.1, hx.1.2, hx.2⟩, fun ⟨h0, h1, h2⟩ => ⟨_, ⟨⟨h0, h1⟩, h2⟩, rfl⟩⟩

/-- Property. The coordinates determine the point. -/
theorem eq_of_hasCoordinates {t : T.Tet} {x : Fin 4 → ℝ} {p q : M} (hp : HasCoordinates T t x p)
    (hq : HasCoordinates T t x q) : p = q := by
  obtain ⟨_, rfl⟩ := hp
  obtain ⟨_, rfl⟩ := hq
  rfl

/-- Property. Every point of the space lies in some tetrahedron. -/
theorem exists_hasCoordinates (p : M) : ∃ t x, HasCoordinates T t x p := by
  obtain ⟨⟨t, x, hx⟩, h⟩ := Quot.exists_rep (T.homeo.symm p)
  exact ⟨t, x, hx, by rw [h, Homeomorph.apply_symm_apply]⟩

/-- Property. A set is open when the coordinates of its points in every tetrahedron form an open
set of the tetrahedron: the space has the quotient topology. -/
theorem isOpen_iff (U : Set M) : IsOpen U ↔ ∀ t, ∃ V : Set (Fin 4 → ℝ), IsOpen V ∧
    ∀ x p, HasCoordinates T t x p → (p ∈ U ↔ x ∈ V) := by
  rw [← T.homeo.isOpen_preimage]
  have h : IsOpen (T.homeo ⁻¹' U) ↔ IsOpen (Quot.mk _ ⁻¹' (T.homeo ⁻¹' U) :
      Set (Σ t : T.Tet, truncatedTetrahedron (T.ideal t))) := Iff.rfl
  rw [h, isOpen_sigma_iff]
  refine forall_congr' fun t => isOpen_induced_iff.trans (exists_congr fun V => and_congr_right
    fun _ => ⟨fun h x p hp => ?_, fun h => Set.ext fun x => (h x _ ⟨x.2, rfl⟩).symm⟩)
  obtain ⟨hx, rfl⟩ := hp
  exact (Set.ext_iff.1 h ⟨x, hx⟩).symm

/-- Property. A point on a face has coordinates in the tetrahedra on both sides, and the gluing map
of the face carries the ones to the others. -/
theorem hasCoordinates_glue (f : T.Face) {x : Fin 4 → ℝ} {p : M}
    (h : HasCoordinates T (T.side (f, false)).1 x p) (hx : x (T.side (f, false)).2 = 0) :
    HasCoordinates T (T.side (f, true)).1 (fun b => x ((T.perm f).symm b)) p := by
  obtain ⟨hm, rfl⟩ := h
  have hm' : (fun b => x ((T.perm f).symm b)) ∈
      truncatedTetrahedron (T.ideal (T.side (f, true)).1) := by
    refine ⟨⟨fun b => hm.1.1 _, ((T.perm f).symm.sum_comp x).trans hm.1.2⟩, fun b hb => ?_⟩
    by_cases h : (T.perm f).symm b = (T.side (f, false)).2
    · refine le_of_eq_of_le ((congrArg x h).trans hx) ?_
      norm_num
    · refine hm.2 _ ((T.ideal_perm f _ h).1 ?_)
      rwa [Equiv.apply_symm_apply]
  refine ⟨hm', congrArg T.homeo (Eq.symm (Quot.sound ?_))⟩
  exact ⟨f, rfl, hx, rfl, rfl⟩

/-- Property. The coordinates of a point inside a tetrahedron are its only ones. -/
theorem eq_of_forall_pos {t t' : T.Tet} {x x' : Fin 4 → ℝ} {p : M} (h : HasCoordinates T t x p)
    (hx : ∀ a, 0 < x a) (h' : HasCoordinates T t' x' p) : t' = t ∧ x' = x := by
  obtain ⟨hm, rfl⟩ := h
  obtain ⟨hm', h'⟩ := h'
  have key : ∀ y z, Relation.EqvGen (GlueStep T.side T.perm T.ideal) y z →
      ((∀ a, 0 < (y.2 : Fin 4 → ℝ) a) ∨ ∀ a, 0 < (z.2 : Fin 4 → ℝ) a) → y = z := by
    intro y z hyz
    induction hyz with
    | rel y z h =>
      obtain ⟨f, -, h0, -, h1⟩ := h
      rintro (h | h)
      · exact absurd h0 (h _).ne'
      · have := h (T.perm f (T.side (f, false)).2)
        rw [h1, Function.comp_apply, Equiv.symm_apply_apply, h0] at this
        exact absurd this (lt_irrefl 0)
    | refl _ => exact fun _ => rfl
    | symm _ _ _ ih => exact fun h => (ih h.symm).symm
    | trans y z w _ _ ih ih' =>
      rintro (h | h)
      · obtain rfl := ih (Or.inl h)
        exact ih' (Or.inl h)
      · obtain rfl := ih' (Or.inr h)
        exact ih (Or.inr h)
  have := key _ _ (Quot.eqvGen_exact (T.homeo.injective h')) (Or.inr hx)
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj this
  exact ⟨rfl, congrArg Subtype.val (eq_of_heq h2)⟩

/-- Example. The coordinate hyperplanes cut the unit sphere of `ℝ⁴` into sixteen tetrahedra, one for
every choice of four signs; balls around their vertices are taken out.  The barycentric coordinates
of a point are the squares of its coordinates in `ℝ⁴`. -/
theorem octants_iff (t : Fin 4 → Bool) (x : Fin 4 → ℝ) (p) : HasCoordinates octants t x p ↔
    ∀ i, x i = p.1 i ^ 2 ∧ if t i then p.1 i ≤ 0 else 0 ≤ p.1 i := by
  constructor
  · rintro ⟨hx, hp⟩ i
    have hp : p.1 = octantPoint t x := (congrArg Subtype.val hp).symm.trans octants_homeo_mk
    rw [hp, octantPoint_sq hx.1]
    refine ⟨rfl, ?_⟩
    split_ifs with h <;> simp [octantPoint, h]
  · intro h
    have hx : x ∈ truncatedTetrahedron fun _ => True := by
      refine ⟨⟨fun i => (h i).1 ▸ sq_nonneg _, ?_⟩, fun i _ => (h i).1 ▸ p.2.2 i⟩
      simp_rw [fun i => (h i).1, ← EuclideanSpace.real_norm_sq_eq, p.2.1, one_pow]
    refine ⟨hx, Subtype.ext (octants_homeo_mk.trans (PiLp.ext fun i => ?_))⟩
    have := (h i).2
    split_ifs at this with ht
    · simp [octantPoint, ht, (h i).1, Real.sqrt_sq_eq_abs, abs_of_nonpos this]
    · simp [octantPoint, ht, (h i).1, Real.sqrt_sq_eq_abs, abs_of_nonneg this]

/-- Example. In the rotated tetrahedron the side opposite to `0` is glued to the side opposite to
`1` by the rotation `0 ↦ 1 ↦ 2 ↦ 3 ↦ 0`, so the points of these sides have two quadruples of
coordinates in the same tetrahedron. -/
theorem rotatedTetrahedron_iff (a b c : ℝ) (p) :
    HasCoordinates rotatedTetrahedron () ![0, a, b, c] p ↔
      HasCoordinates rotatedTetrahedron () ![c, 0, a, b] p := by
  have hr : (fun i => ![0, a, b, c] ((rotatedTetrahedron.perm (0 : Fin 2)).symm i)) =
      ![c, 0, a, b] := by
    funext i
    fin_cases i <;> rfl
  have key : ∀ p, HasCoordinates rotatedTetrahedron () ![0, a, b, c] p →
      HasCoordinates rotatedTetrahedron () ![c, 0, a, b] p := fun p h => by
    rw [← hr]
    exact hasCoordinates_glue rotatedTetrahedron (0 : Fin 2) h rfl
  refine ⟨key p, fun h => ?_⟩
  obtain ⟨h0, h1, -⟩ := (exists_iff rotatedTetrahedron () ![c, 0, a, b]).1 ⟨p, h⟩
  obtain ⟨q, hq⟩ := (exists_iff rotatedTetrahedron () ![0, a, b, c]).2 ⟨fun i => by
    fin_cases i
    exacts [le_rfl, h0 2, h0 3, h0 0], by
      change c + 0 + a + b = 1 at h1
      change 0 + a + b + c = 1
      linarith, fun _ => False.elim⟩
  rwa [eq_of_hasCoordinates _ h (key q hq)]

/-- Non-example. A vertex that is cut off is not a point of the tetrahedron. -/
theorem not_hasCoordinates_single {t : T.Tet} {a : Fin 4} (h : T.ideal t a) (p : M) :
    ¬ HasCoordinates T t (Pi.single a 1) p := fun ⟨hx, _⟩ => by
  have := hx.2 a h
  rw [Pi.single_eq_same] at this
  norm_num at this

end ComparisonTheorems.IdealTriangulation.CoordinatesSanity
