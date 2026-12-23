import Canon.Tangle.Higher.Tang
import Canon.Lemmas.Tangle.Higher.Configuration
import Canon.Lemmas.Tangle.Higher.TiltedLine
import Canon.Lemmas.Tangle.Higher.EmptyLevel
import Canon.Lemmas.Tangle.Higher.Globular
import Canon.Lemmas.Tangle.Higher.Stabilize
import Canon.Lemmas.Tangle.Higher.Juxtapose
import Canon.Lemmas.Tangle.Higher.Glue
import Canon.Lemmas.Tangle.Higher.Rectilinear
import Canon.Lemmas.Tangle.Higher.Moving
import Canon.Lemmas.Tangle.Higher.FramedCup
import Canon.Lemmas.Tangle.Higher.PointCount
import Canon.Lemmas.Tangle.Higher.SingleInterval
import Canon.Lemmas.Tangle.Higher.StrictSegal

/-!
# Tests for the multi-simplicial spaces of framed tangles

The tests check `HigherTangle.Tang` against the higher categories of framed tangles of Lurie and
of Ayala and Francis, presented in the manner of Calaque and Scheimbauer.  The simplices of a
level are the families of framed tangles; a map of `Δ` in the spatial direction pulls the family
and its framings back; a map of `Δ^(e+n)` selects intervals, cuts the manifold down to the box
that they span and restricts the framing.  Forgetting the framings is a map to the space of
embedded bordisms.  The parallel sheets over a finite configuration of points are tangles of
every level, and a tilted line of the plane is a 1-morphism of framed curves: its source is its
part over the first interval and its target is its part over the second; with three intervals
it has two composable parts and their composite as faces.  A cup, an arc of a parabola, is a
1-morphism from the empty tangle to a tangle with two arcs.  Composable families of framed curves
glue, in exactly one way, to a family with the intervals of both, and the same holds for tangles
of every dimension in each direction: the strict Segal condition.  Behind an index `0` the space is essentially constant in the later
directions, the condition that separates `n`-fold from `n`-uple Segal spaces.  No tangle meets an
interval of a delooping direction, a level with a single interval in such a direction has only
empty tangles and is weakly contractible, and the other levels contain tangles that are not
empty.  The tangles of dimension zero are finite configurations of points; with no box
direction, the vertices of their space are exactly the finite subsets of `ℝ^r`; the number of
points is constant along every simplex, so that the space is a disjoint union over this number.

The linear inclusion of `ℝ^r` in `ℝ^(r+1)` induces a map `stabilize r e n` of multi-simplicial
spaces from the tangles in `ℝ^r × ℝ^e × ℝ^n` to those in `ℝ^(r+1) × ℝ^e × ℝ^n`, the functor
`Tang_{k,n} → Tang_{k,n+1}` of Lurie's Remark 4.4.3: it keeps the intervals, places the manifold
in the hyperplane, adds the new direction to every plane of the framing, is injective, and
misses every tangle that leaves the hyperplane.

The vectors of `ℝ^r` act on the tangles by translation (`translate a`), two tangles with the same
intervals and disjoint manifolds have exactly one union, and for `r ≥ 1` two tangles can always
be translated apart, while for `r = 0` a tangle that is not empty cannot be moved off itself.
Every vertex of a level is joined to each of its translates by an edge, a family that moves the
tangle; for the tangles of dimension zero this is a path of configurations from the origin to
any other point, and every smooth bounded family of configurations of distinct points over the
extended simplex is a simplex.

The rectilinear maps `x ↦ c • x + a` of `ℝ^r`, `c > 0`, act on the tangles (`rect c hc a`),
compatibly with composition, and carry the tangles over the open unit disk exactly to the tangles
over the little disk with the centre `a` and the radius `c`; every family of tangles lies over
the unit disk after a rescaling.  For pairwise disjoint little disks in the unit disk, tangles
over the unit disk with the same intervals have exactly one union of their images, again over the
unit disk, and unions commute with the structure maps: the map
`Tang_{k,n} × ⋯ × Tang_{k,n} → Tang_{k,n}` that Lurie assigns to a rectilinear embedding of
several disks in a disk, on tangles with common intervals.  It sends copies of the origin to the
configuration of the centres of the disks.
-/

namespace HigherTangle

namespace Tang

namespace Sanity

open CategoryTheory Opposite Simplicial HigherBord

open scoped ContDiff

variable {r e n : ℕ}

/-! ### Levels and structure maps -/

/-- The `l`-simplices of the level `K` are the families, over the extended `l`-simplex, of framed
tangles with as many intervals in each direction as `K` has vertices. -/
theorem obj_obj (r e n : ℕ) (K : Fin (e + n) → SimplexCategory) (l : ℕ) :
    ((Tang r e n).obj (op K)).obj (op ⦋l⦌) = TangSimplex r e n (fun i => (K i).len) l :=
  rfl

/-- A map of `Δ` in the spatial direction replaces the manifold by its preimage: the fibre over
`s` becomes the fibre over the image of `s`. -/
theorem map_spatial_M (K : (Fin (e + n) → SimplexCategory)ᵒᵖ) {L L' : SimplexCategoryᵒᵖ}
    (f : L ⟶ L') (σ : ((Tang r e n).obj K).obj L) :
    (((Tang r e n).obj K).map f σ).M = Total.map f.unop.toOrderHom ⁻¹' σ.M :=
  rfl

/-- A map of `Δ` in the spatial direction restricts the intervals along the induced map of
extended simplices. -/
theorem map_spatial_I (K : (Fin (e + n) → SimplexCategory)ᵒᵖ) {L L' : SimplexCategoryᵒᵖ}
    (f : L ⟶ L') (σ : ((Tang r e n).obj K).obj L) (i : Fin (e + n))
    (j : Fin ((K.unop i).len + 1)) (s : ExtSimplex L'.unop.len) :
    ((((Tang r e n).obj K).map f σ).I i).a j s =
        (σ.I i).a j (ExtSimplex.map f.unop.toOrderHom s) ∧
      ((((Tang r e n).obj K).map f σ).I i).b j s =
        (σ.I i).b j (ExtSimplex.map f.unop.toOrderHom s) :=
  ⟨rfl, rfl⟩

/-- A map of `Δ` in the spatial direction keeps the framings: the fibre over `s` of the new
family is framed as the fibre over the image of `s` of the old one. -/
theorem map_spatial_framing (K : (Fin (e + n) → SimplexCategory)ᵒᵖ) {L L' : SimplexCategoryᵒᵖ}
    (f : L ⟶ L') (σ : ((Tang r e n).obj K).obj L) (s : ExtSimplex L'.unop.len) :
    (((Tang r e n).obj K).map f σ).framing s =
      σ.framing (ExtSimplex.map f.unop.toOrderHom s) :=
  rfl

/-- The vertices of a simplex.  The `i`-th vertex of an `l`-simplex of a level is the tangle over
the `i`-th vertex of the extended simplex: its manifold is the fibre of the family over that
vertex, and its intervals are the intervals of the family there. -/
theorem map_const (K : (Fin (e + n) → SimplexCategory)ᵒᵖ) (l : ℕ) (i : Fin (l + 1))
    (σ : ((Tang r e n).obj K).obj (op ⦋l⦌)) (s : ExtSimplex 0) :
    fibre (((Tang r e n).obj K).map (SimplexCategory.const ⦋0⦌ ⦋l⦌ i).op σ).M s =
        fibre σ.M (ExtSimplex.vertex i) ∧
      ∀ (d : Fin (e + n)) (j : Fin ((K.unop d).len + 1)),
        ((((Tang r e n).obj K).map (SimplexCategory.const ⦋0⦌ ⦋l⦌ i).op σ).I d).a j s =
            (σ.I d).a j (ExtSimplex.vertex i) ∧
          ((((Tang r e n).obj K).map (SimplexCategory.const ⦋0⦌ ⦋l⦌ i).op σ).I d).b j s =
            (σ.I d).b j (ExtSimplex.vertex i) := by
  have h : ExtSimplex.map (SimplexCategory.const ⦋0⦌ ⦋l⦌ i).toOrderHom s =
      ExtSimplex.vertex i := by
    have hs : s.1 0 = 1 := by simpa using s.2
    refine Subtype.ext (funext fun j => ?_)
    change ExtSimplex.pushforward (fun _ => i) s.1 j = (Pi.single i 1 : Fin (l + 1) → ℝ) j
    by_cases hij : i = j
    · subst hij
      simp [ExtSimplex.pushforward, hs]
    · simp [ExtSimplex.pushforward, hij, Ne.symm hij]
  refine ⟨?_, fun d j => ⟨?_, ?_⟩⟩
  · change {v | (_, _, ExtSimplex.map (SimplexCategory.const ⦋0⦌ ⦋l⦌ i).toOrderHom s) ∈ σ.M} = _
    rw [h]
    rfl
  · change (σ.I d).a j (ExtSimplex.map (SimplexCategory.const ⦋0⦌ ⦋l⦌ i).toOrderHom s) = _
    rw [h]
  · change (σ.I d).b j (ExtSimplex.map (SimplexCategory.const ⦋0⦌ ⦋l⦌ i).toOrderHom s) = _
    rw [h]

/-- A map `g` of `Δ^(e+n)` selects, in each direction `i`, the intervals with indices in the
image of `g i`: the `j`-th interval of the new tangle is the interval `g i j` of the old one. -/
theorem map_simplicial_I {K K' : (Fin (e + n) → SimplexCategory)ᵒᵖ} (g : K ⟶ K')
    (L : SimplexCategoryᵒᵖ) (σ : ((Tang r e n).obj K).obj L) (i : Fin (e + n))
    (j : Fin ((K'.unop i).len + 1)) (s : ExtSimplex L.unop.len) :
    ((((Tang r e n).map g).app L σ).I i).a j s = (σ.I i).a ((g.unop i).toOrderHom j) s ∧
      ((((Tang r e n).map g).app L σ).I i).b j s = (σ.I i).b ((g.unop i).toOrderHom j) s :=
  ⟨rfl, rfl⟩

/-- A map `g` of `Δ^(e+n)` cuts the manifold down to its part over the box spanned by the
selected intervals: from the left end point of the first of them to the right end point of the
last, in each direction. -/
theorem mem_map_simplicial_M_iff {K K' : (Fin (e + n) → SimplexCategory)ᵒᵖ} (g : K ⟶ K')
    (L : SimplexCategoryᵒᵖ) (σ : ((Tang r e n).obj K).obj L)
    (x : Total r (e + n) L.unop.len) :
    x ∈ (((Tang r e n).map g).app L σ).M ↔ x ∈ σ.M ∧ ∀ i : Fin (e + n),
      (σ.I i).a ((g.unop i).toOrderHom 0) x.2.2 < x.2.1 i ∧
        x.2.1 i < (σ.I i).b ((g.unop i).toOrderHom (Fin.last _)) x.2.2 :=
  Iff.rfl

/-- A map of `Δ^(e+n)` restricts the framings: at a point of the smaller manifold the homotopy
is the one of the old tangle. -/
theorem map_simplicial_framing {K K' : (Fin (e + n) → SimplexCategory)ᵒᵖ} (g : K ⟶ K')
    (L : SimplexCategoryᵒᵖ) (σ : ((Tang r e n).obj K).obj L) (s : ExtSimplex L.unop.len)
    (v : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)))
    (hv : v ∈ fibre (((Tang r e n).map g).app L σ).M s) (t : unitInterval) :
    ((((Tang r e n).map g).app L σ).framing s).toFun ⟨v, hv⟩ t =
      (σ.framing s).toFun ⟨v, hv.1⟩ t :=
  rfl

/-! ### The underlying bordisms -/

/-- Forgetting the framings is a map of multi-simplicial spaces from the framed tangles in
`ℝ^r × ℝ^e × ℝ^n` to the `n`-dimensional bordisms embedded in `ℝ^r × ℝ^(e+n)`. -/
theorem exists_forget (r e n : ℕ) :
    ∃ φ : Tang r e n ⟶ PBordV r n (e + n), ∀ (K : (Fin (e + n) → SimplexCategory)ᵒᵖ)
      (L : SimplexCategoryᵒᵖ) (σ : ((Tang r e n).obj K).obj L),
      (φ.app K).app L σ = σ.toPBordSimplex :=
  ⟨{ app := fun _ =>
        { app := fun _ => TypeCat.ofHom fun σ => σ.toPBordSimplex
          naturality := fun _ _ _ => rfl }
     naturality := fun _ _ _ => rfl }, fun _ _ _ => rfl⟩

/-! ### Tangles in all dimensions: parallel sheets -/

/-- For every finite set `A` of points of `ℝ^r × (-1, 1)^e`, at every level and in every
simplicial degree, the parallel sheets over `A`, the part of `A × ℝ^n` whose box coordinates
lie between `-3` and the right end point of the last standard interval, are the manifold in
every fibre of a family of framed tangles.  For `e = 0` and the level `(0, …, 0)` these are
objects: the finite sets of points of `ℝ^r`, spread out over the cube `(-3, -1)^n`. -/
theorem exists_fibre_eq_sheets (A : Set ((Fin r → ℝ) × (Fin e → ℝ))) (hA : A.Finite)
    (hA1 : ∀ p ∈ A, ∀ b, |p.2 b| < 1) (n : ℕ) (K : (Fin (e + n) → SimplexCategory)ᵒᵖ)
    (L : SimplexCategoryᵒᵖ) :
    ∃ σ : ((Tang r e n).obj K).obj L, ∀ s : ExtSimplex L.unop.len, fibre σ.M s =
      {v | (fun a => v (Sum.inl a), fun b => v (Sum.inr (Fin.castAdd n b))) ∈ A ∧
        ∀ i : Fin (e + n), -3 < v (Sum.inr i) ∧
          v (Sum.inr i) < 4 * ((K.unop i).len : ℝ) - 1} :=
  ⟨TangSimplex.sheets A hA hA1 n _ _, fun s => Set.ext fun v =>
    TangSimplex.mem_fibre_sheets_iff A hA hA1 s v⟩

/-- The origin as an object.  With no delooping direction, the origin of `ℝ^r`, spread out over
the cube `(-3, -1)^n`, is the manifold in every fibre of a family of framed tangles of the level
`(0, …, 0)`, in every simplicial degree: the object that the tangle hypothesis evaluates at. -/
theorem exists_origin (r n : ℕ) (L : SimplexCategoryᵒᵖ) :
    ∃ σ : ((Tang r 0 n).obj (op fun _ => ⦋0⦌)).obj L, ∀ s : ExtSimplex L.unop.len,
      fibre σ.M s = {v | (∀ a, v (Sum.inl a) = 0) ∧
        ∀ i : Fin (0 + n), -3 < v (Sum.inr i) ∧ v (Sum.inr i) < -1} := by
  obtain ⟨σ, hσ⟩ := exists_fibre_eq_sheets (r := r) (e := 0)
    ({((0 : Fin r → ℝ), (0 : Fin 0 → ℝ))} : Set _) (Set.finite_singleton _) (by simp) n
    (op fun _ => ⦋0⦌) L
  refine ⟨σ, fun s => ?_⟩
  rw [hσ]
  ext v
  have h1 : ((fun a => v (Sum.inl a), fun b : Fin 0 => v (Sum.inr (Fin.castAdd n b))) ∈
      ({((0 : Fin r → ℝ), (0 : Fin 0 → ℝ))} : Set _)) ↔ ∀ a, v (Sum.inl a) = 0 := by
    rw [Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · exact fun h a => congrFun h.1 a
    · exact fun h => ⟨funext h, funext fun b => b.elim0⟩
  simp only [Set.mem_ofPred_eq, h1]
  norm_num

/-! ### A 1-morphism with its source and its target -/

/-- A framed curve as a 1-morphism, with its source.  The part of the line `x = c y` of the
plane with `-3 < y < 3` is the manifold of a vertex of the level `(1)` of the space of framed
curves in `ℝ^1 × ℝ^1`; its face along the inclusion of the vertex `0`, the source, is the part of
the line with `-3 < y < -1`. -/
theorem exists_line_source (c : ℝ) :
    ∃ σ : ((Tang 1 0 1).obj (op fun _ => ⦋1⦌)) _⦋0⦌,
      (∀ s, fibre σ.M s =
        {v | v (Sum.inl 0) = c * v (Sum.inr 0) ∧ -3 < v (Sum.inr 0) ∧ v (Sum.inr 0) < 3}) ∧
      ∀ s, fibre (((Tang 1 0 1).map (Quiver.Hom.op (X := fun _ => ⦋0⦌) (Y := fun _ => ⦋1⦌)
          fun _ => SimplexCategory.δ 1)).app _ σ).M s =
        {v | v (Sum.inl 0) = c * v (Sum.inr 0) ∧ -3 < v (Sum.inr 0) ∧ v (Sum.inr 0) < -1} := by
  obtain ⟨σ, h, hs, -⟩ := Tang.exists_line_source_target c
  exact ⟨σ, h, hs⟩

/-- The same framed curve with its target: the face along the inclusion of the vertex `1` is the
part of the line with `1 < y < 3`. -/
theorem exists_line_target (c : ℝ) :
    ∃ σ : ((Tang 1 0 1).obj (op fun _ => ⦋1⦌)) _⦋0⦌,
      (∀ s, fibre σ.M s =
        {v | v (Sum.inl 0) = c * v (Sum.inr 0) ∧ -3 < v (Sum.inr 0) ∧ v (Sum.inr 0) < 3}) ∧
      ∀ s, fibre (((Tang 1 0 1).map (Quiver.Hom.op (X := fun _ => ⦋0⦌) (Y := fun _ => ⦋1⦌)
          fun _ => SimplexCategory.δ 0)).app _ σ).M s =
        {v | v (Sum.inl 0) = c * v (Sum.inr 0) ∧ 1 < v (Sum.inr 0) ∧ v (Sum.inr 0) < 3} := by
  obtain ⟨σ, h, -, ht⟩ := Tang.exists_line_source_target c
  exact ⟨σ, h, ht⟩

/-- The part of the parabola `t = 1/2 + 2 v^2` of the plane `ℝ^1 × ℝ^1`, with the coordinates
`(v, t)`, over `a < t < b`. -/
def cupPart (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1))) :=
  {v | v (Sum.inr 0) = 1 / 2 + 2 * v (Sum.inl 0) ^ 2 ∧ a < v (Sum.inr 0) ∧ v (Sum.inr 0) < b}

/-- A cup as a 1-morphism from the empty tangle to two arcs.  The arc of the parabola
`t = 1/2 + 2 v^2` over `0 < t < 1` is the manifold of a vertex of the level `(1)` of the space of
framed curves in `ℝ^1 × ℝ^1`; its face along the inclusion of the vertex `0`, the source, is
empty, and its face along the inclusion of the vertex `1`, the target, consists of the two arcs
of the parabola over `3/4 < t < 1`. -/
theorem exists_cup_source_target :
    ∃ σ : ((Tang 1 0 1).obj (op fun _ => ⦋1⦌)) _⦋0⦌,
      (∀ s, fibre σ.M s = cupPart 0 1) ∧
      (((Tang 1 0 1).map (Quiver.Hom.op (X := fun _ => ⦋0⦌) (Y := fun _ => ⦋1⦌)
          fun _ => SimplexCategory.δ 1)).app _ σ).M = ∅ ∧
      ∀ s, fibre (((Tang 1 0 1).map (Quiver.Hom.op (X := fun _ => ⦋0⦌) (Y := fun _ => ⦋1⦌)
          fun _ => SimplexCategory.δ 0)).app _ σ).M s = cupPart (3 / 4) 1 := by
  obtain ⟨σ, h, hs, ht⟩ := Tang.exists_cup_source_target
  refine ⟨σ, fun s => ?_, hs, ht⟩
  rw [h]
  ext v
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by nlinarith [sq_nonneg (v (Sum.inl 0))], h2⟩
  · rintro ⟨h1, -, h2⟩
    exact ⟨h1, h2⟩

/-- The part of the line `x = c y` of the plane `ℝ^1 × ℝ^1` with `a < y < b`. -/
def linePart (c a b : ℝ) : Set (EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1))) :=
  {v | v (Sum.inl 0) = c * v (Sum.inr 0) ∧ a < v (Sum.inr 0) ∧ v (Sum.inr 0) < b}

/-- The face of a vertex of the level `(2)` of the space of framed curves in `ℝ^1 × ℝ^1` that
omits the interval with index `i`: a vertex of the level `(1)`. -/
noncomputable def face (i : Fin 3) (σ : ((Tang 1 0 1).obj (op fun _ => ⦋2⦌)) _⦋0⦌) :
    ((Tang 1 0 1).obj (op fun _ => ⦋1⦌)) _⦋0⦌ :=
  ((Tang 1 0 1).map (Quiver.Hom.op (X := fun _ => ⦋1⦌) (Y := fun _ => ⦋2⦌)
    fun _ => SimplexCategory.δ i)).app _ σ

/-- Composition of 1-morphisms.  Some vertex of the level `(2)` of the space of framed curves in
`ℝ^1 × ℝ^1`, a framed curve with three intervals, has the following faces: the face that omits
the last interval is the part of the line `x = c y` with `-3 < y < 3`, the face that omits the
first interval is the part with `1 < y < 7`, and the face that omits the middle interval, the
composite of the two, is their union, the part with `-3 < y < 7`. -/
theorem exists_line_composite (c : ℝ) :
    ∃ σ : ((Tang 1 0 1).obj (op fun _ => ⦋2⦌)) _⦋0⦌,
      (∀ s, fibre (face 2 σ).M s = linePart c (-3) 3) ∧
        (∀ s, fibre (face 0 σ).M s = linePart c 1 7) ∧
          ∀ s, fibre (face 1 σ).M s = linePart c (-3) 7 :=
  Tang.exists_line_composite c

/-- The framing of a framed curve on a tilted line `x = c y`, `c ≠ 0`, is not constant in time:
at every point it turns the normal line of the curve to the base line. -/
theorem framing_zero_ne_one_of_fibre_eq_line (K : (Fin (0 + 1) → SimplexCategory)ᵒᵖ)
    (L : SimplexCategoryᵒᵖ) (σ : ((Tang 1 0 1).obj K).obj L) (s : ExtSimplex L.unop.len) {c : ℝ}
    (hc : c ≠ 0)
    (hσ : fibre σ.M s =
      {v | v (Sum.inl 0) = c * v (Sum.inr 0) ∧ -3 < v (Sum.inr 0) ∧ v (Sum.inr 0) < 3})
    (x : fibre σ.M s) : (σ.framing s).toFun x 0 ≠ (σ.framing s).toFun x 1 :=
  TangSimplex.framing_zero_ne_one_of_fibre_eq_line σ s hc hσ x

/-! ### Composition: the strict Segal condition for framed curves -/

/-- The part of a family of framed curves with `m + 1` intervals over its intervals with the
indices `i, …, i + j`: its image under the structure map of the inclusion of these indices. -/
noncomputable def part (r : ℕ) {m : ℕ} (i j : ℕ) (h : i + j ≤ m) {L : SimplexCategoryᵒᵖ}
    (σ : ((Tang r 0 1).obj (op fun _ => ⦋m⦌)).obj L) :
    ((Tang r 0 1).obj (op fun _ => ⦋j⦌)).obj L :=
  ((Tang r 0 1).map (Quiver.Hom.op fun _ => SimplexCategory.subinterval i j h :
    op (fun _ : Fin (0 + 1) => ⦋m⦌) ⟶ op fun _ => ⦋j⦌)).app L σ

/-- Gluing, the strict Segal condition for framed curves.  Two families of framed curves in
`ℝ^r × ℝ`, with `p + 1` and with `q + 1` intervals, such that the part of the first over its last
interval is the part of the second over its first interval, are the part over the first `p + 1`
intervals and the part over the last `q + 1` intervals of exactly one family with `p + q + 1`
intervals: composable tangles have exactly one composite, and a tangle with several intervals is
the same thing as the chain of its parts. -/
theorem existsUnique_glue (r p q : ℕ) (L : SimplexCategoryᵒᵖ)
    (σ₁ : ((Tang r 0 1).obj (op fun _ => ⦋p⦌)).obj L)
    (σ₂ : ((Tang r 0 1).obj (op fun _ => ⦋q⦌)).obj L)
    (h : part r p 0 le_rfl σ₁ = part r 0 0 (Nat.zero_le q) σ₂) :
    ∃! σ : ((Tang r 0 1).obj (op fun _ => ⦋p + q⦌)).obj L,
      part r 0 p (by omega) σ = σ₁ ∧ part r p q le_rfl σ = σ₂ :=
  TangSimplex.existsUnique_glue
    (SimplexCategory.subinterval (n := p) p 0 le_rfl).toOrderHom
    (SimplexCategory.subinterval (n := q) 0 0 (Nat.zero_le q)).toOrderHom
    (SimplexCategory.subinterval (n := p + q) 0 p (by omega)).toOrderHom
    (SimplexCategory.subinterval (n := p + q) p q le_rfl).toOrderHom
    (Fin.ext (Nat.zero_add p)) rfl (fun _ => rfl) (fun _ => rfl) σ₁ σ₂ h

/-- The strict Segal condition in every direction: in the slice in the direction `i` through any
multi-index, two simplices of the levels `p` and `q` such that the last vertex of the first is
the first vertex of the second are the two parts of exactly one simplex of the level `p + q`. -/
theorem existsUnique_slice_glue (r e n : ℕ) (i : Fin (e + n))
    (k : Fin (e + n) → SimplexCategory) (p q : ℕ) (L : SimplexCategoryᵒᵖ)
    (σ₁ : ((HigherCat.NUpleSimplicialSpace.slice (Tang r e n) i k).obj (op ⦋p⦌)).obj L)
    (σ₂ : ((HigherCat.NUpleSimplicialSpace.slice (Tang r e n) i k).obj (op ⦋q⦌)).obj L)
    (h : ((HigherCat.NUpleSimplicialSpace.slice (Tang r e n) i k).map
        (SimplexCategory.const ⦋0⦌ ⦋p⦌ (Fin.last p)).op).app L σ₁ =
      ((HigherCat.NUpleSimplicialSpace.slice (Tang r e n) i k).map
        (SimplexCategory.const ⦋0⦌ ⦋q⦌ 0).op).app L σ₂) :
    ∃! σ : ((HigherCat.NUpleSimplicialSpace.slice (Tang r e n) i k).obj (op ⦋p + q⦌)).obj L,
      ((HigherCat.NUpleSimplicialSpace.slice (Tang r e n) i k).map
          (SimplexCategory.subinterval (n := p + q) 0 p (by omega)).op).app L σ = σ₁ ∧
        ((HigherCat.NUpleSimplicialSpace.slice (Tang r e n) i k).map
          (SimplexCategory.subinterval (n := p + q) p q le_rfl).op).app L σ = σ₂ :=
  Tang.existsUnique_slice_glue r e n i k p q L σ₁ σ₂ h

/-! ### Globularity -/

/-- The space of framed tangles is globular: for every direction `i` and all values of the indices
before it, with the `i`-th index equal to `0` the degeneracy maps in the later directions are weak
homotopy equivalences.  This is the condition that makes a multiple Segal space present a higher
category: a 2-morphism, say, has no vertical boundary beyond the identities of its ends. -/
theorem isEssentiallyConstant_freeze (r e n : ℕ) (i : Fin (e + n))
    (k : Fin (e + n) → SimplexCategory) :
    HigherCat.IsEssentiallyConstant ((HigherCat.freezeFunctor i k).op ⋙ Tang r e n) :=
  Tang.isEssentiallyConstant_freeze r e n i k

/-! ### The delooping directions -/

/-- No point of a framed tangle has one of its first `e` box coordinates in an interval. -/
theorem not_mem_interval (K : (Fin (e + n) → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
    (σ : ((Tang r e n).obj K).obj L) (i : Fin (e + n)) (hi : (i : ℕ) < e)
    (j : Fin ((K.unop i).len + 1)) (x : Total r (e + n) L.unop.len) (hx : x ∈ σ.M) :
    ¬ ((σ.I i).a j x.2.2 ≤ x.2.1 i ∧ x.2.1 i ≤ (σ.I i).b j x.2.2) :=
  TangSimplex.not_mem_interval σ i hi j hx

/-- A level with a single interval in one of the first `e` directions contains only empty
tangles. -/
theorem M_eq_empty (K : (Fin (e + n) → SimplexCategory)ᵒᵖ) (i : Fin (e + n)) (hi : (i : ℕ) < e)
    (hK : (K.unop i).len = 0) (L : SimplexCategoryᵒᵖ) (σ : ((Tang r e n).obj K).obj L) :
    σ.M = ∅ :=
  TangSimplex.M_eq_empty σ i hi hK

/-- A level with a single interval in one of the first `e` directions is weakly contractible:
its tangles are the empty tangles, one for each family of intervals. -/
theorem isWeakEquivalence_toUnit_of_len_eq_zero (K : (Fin (e + n) → SimplexCategory)ᵒᵖ)
    (i : Fin (e + n)) (hi : (i : ℕ) < e) (hK : (K.unop i).len = 0) :
    HigherCat.IsWeakEquivalence (CartesianMonoidalCategory.toUnit ((Tang r e n).obj K)) :=
  Tang.isWeakEquivalence_toUnit_of_len_eq_zero K i hi hK

/-- Without delooping directions a level with a single interval in the first direction is not
weakly contractible: a family of tangles over such a level is empty as soon as one of its
members is, so that no chain of edges joins the empty tangle and the framed point. -/
theorem not_isWeakEquivalence_toUnit_of_len_eq_zero (r : ℕ)
    (K : (Fin (0 + n) → SimplexCategory)ᵒᵖ) (i : Fin (0 + n)) (hi : (i : ℕ) = 0)
    (hK : (K.unop i).len = 0) :
    ¬ HigherCat.IsWeakEquivalence (CartesianMonoidalCategory.toUnit ((Tang r 0 n).obj K)) :=
  Tang.not_isWeakEquivalence_toUnit_of_len_eq_zero r K i hi hK

/-- A level with at least two intervals in each of the first `e` directions contains tangles
that are not empty. -/
theorem exists_nonempty (r : ℕ) (K : (Fin (e + n) → SimplexCategory)ᵒᵖ)
    (hK : ∀ i : Fin (e + n), (i : ℕ) < e → 1 ≤ (K.unop i).len) (L : SimplexCategoryᵒᵖ) :
    ∃ σ : ((Tang r e n).obj K).obj L, σ.M.Nonempty :=
  ⟨TangSimplex.point r e n _ _, TangSimplex.point_M_nonempty r _ hK⟩

/-! ### Tangles of dimension zero: configurations of points -/

/-- The fibres of the framed tangles of dimension zero are finite sets of points, at every
level. -/
theorem finite_fibre (K : (Fin (e + 0) → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
    (σ : ((Tang r e 0).obj K).obj L) (s : ExtSimplex L.unop.len) : (fibre σ.M s).Finite :=
  TangSimplex.finite_fibre σ s

/-- With no box direction, the vertices of the space of framed tangles of dimension zero in
`ℝ^r` are the finite subsets of `ℝ^r`: sending a vertex to its fibre is a bijection onto the
set of finite subsets. -/
theorem bijOn_fibre (r : ℕ) (K : (Fin (0 + 0) → SimplexCategory)ᵒᵖ) :
    Set.BijOn (fun σ : ((Tang r 0 0).obj K).obj (op ⦋0⦌) => fibre σ.M (ExtSimplex.vertex 0))
      Set.univ {F | F.Finite} := by
  refine ⟨fun σ _ => TangSimplex.finite_fibre σ _, fun σ _ τ _ h => ?_, fun F hF => ?_⟩
  · exact TangSimplex.eq_of_fibre_eq h
  · obtain ⟨σ, hσ⟩ := (TangSimplex.exists_fibre_eq_iff_finite F _ 0).2 hF
    exact ⟨σ, Set.mem_univ _, hσ _⟩

/-- The number of points is constant along the simplices of the space of framed tangles of
dimension zero, at every level: the simplicial restrictions of a simplex, its vertices say, all
have fibres with the same number of points.  So each level is a disjoint union over the number
of points, as the space `∐_{r ≥ 0} Conf_r(ℝ^k)` of `k`-morphisms in Remark 3.13 of Ayala and
Francis is. -/
theorem ncard_fibre_map_eq (K : (Fin (e + 0) → SimplexCategory)ᵒᵖ)
    {L L' L'' : SimplexCategoryᵒᵖ} (σ : ((Tang r e 0).obj K).obj L) (φ : L ⟶ L') (ψ : L ⟶ L'')
    (s : ExtSimplex L'.unop.len) (s' : ExtSimplex L''.unop.len) :
    (fibre (((Tang r e 0).obj K).map φ σ).M s).ncard =
      (fibre (((Tang r e 0).obj K).map ψ σ).M s').ncard :=
  TangSimplex.ncard_fibre_spatial_eq _ _ σ s s'

/-! ### One more ambient coordinate -/

/-- The map of multi-simplicial spaces from the framed tangles in `ℝ^r × ℝ^e × ℝ^n` to the framed
tangles in `ℝ^(r+1) × ℝ^e × ℝ^n` induced by the linear inclusion of `ℝ^r` in `ℝ^(r+1)` as the
vectors with vanishing last coordinate.  A family of tangles is sent to the same family inside
the hyperplane, with every plane of its framing enlarged by the new coordinate direction; the
naturality squares say that this commutes with all structure maps.  For `e = 0` it presents the
functor from the framed tangles in `ℝ^r × ℝ^n` to those in `ℝ^(r+1) × ℝ^n`. -/
noncomputable def stabilize (r e n : ℕ) : Tang r e n ⟶ Tang (r + 1) e n where
  app K :=
    { app := fun L => TypeCat.ofHom TangSimplex.stabilize
      naturality := fun L L' f => by
        ext σ : 3
        exact TangSimplex.stabilize_spatial f.unop.toOrderHom σ }
  naturality K K' g := by
    ext L σ : 4
    exact TangSimplex.stabilize_reindex (fun i => (g.unop i).toOrderHom) σ

/-- Adding a coordinate keeps the intervals. -/
theorem stabilize_I (K : (Fin (e + n) → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
    (σ : ((Tang r e n).obj K).obj L) : (((stabilize r e n).app K).app L σ).I = σ.I :=
  rfl

/-- Adding a coordinate places the manifold in the hyperplane: a point of
`ℝ^(r+1) × ℝ^(e+n) × |Δ^l|_e` lies in the new manifold exactly when its last coordinate in
`ℝ^(r+1)` vanishes and its other coordinates form a point of the given manifold. -/
theorem mem_stabilize_M_iff (K : (Fin (e + n) → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
    (σ : ((Tang r e n).obj K).obj L) (x : Total (r + 1) (e + n) L.unop.len) :
    x ∈ (((stabilize r e n).app K).app L σ).M ↔
      ((fun i => x.1 i.castSucc, x.2) : Total r (e + n) L.unop.len) ∈ σ.M ∧
        x.1 (Fin.last r) = 0 :=
  Iff.rfl

/-- Adding a coordinate adds the new direction to every plane of the framing: a vector `w` lies
in the plane at the point `v` and the time `t` exactly when the vector of the other coordinates
of `w` lies in the plane of the given tangle at the point of the other coordinates of `v`, at the
time `t`.  In particular the unit vector of the new coordinate lies in every plane. -/
theorem mem_stabilize_framing_iff (K : (Fin (e + n) → SimplexCategory)ᵒᵖ)
    (L : SimplexCategoryᵒᵖ) (σ : ((Tang r e n).obj K).obj L) (s : ExtSimplex L.unop.len)
    (v : EuclideanSpace ℝ (Fin (r + 1) ⊕ Fin (e + n)))
    (hv : v ∈ fibre (((stabilize r e n).app K).app L σ).M s)
    (hv' : (WithLp.toLp 2 (Sum.elim (fun i => v (Sum.inl i.castSucc)) fun j => v (Sum.inr j)) :
      EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))) ∈ fibre σ.M s)
    (t : unitInterval) (w : EuclideanSpace ℝ (Fin (r + 1) ⊕ Fin (e + n))) :
    w ∈ (((((stabilize r e n).app K).app L σ).framing s).toFun ⟨v, hv⟩ t).toSubmodule ↔
      (WithLp.toLp 2 (Sum.elim (fun i => w (Sum.inl i.castSucc)) fun j => w (Sum.inr j)) :
        EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))) ∈
          ((σ.framing s).toFun ⟨_, hv'⟩ t).toSubmodule :=
  TangSimplex.mem_stabilize_framing_iff σ s v hv hv' t w

/-- Adding a coordinate is injective: a framed tangle in `ℝ^r × ℝ^e × ℝ^n` is determined by the
tangle in `ℝ^(r+1) × ℝ^e × ℝ^n` that it becomes. -/
theorem stabilize_injective (K : (Fin (e + n) → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ) :
    Function.Injective fun σ : ((Tang r e n).obj K).obj L => ((stabilize r e n).app K).app L σ :=
  TangSimplex.stabilize_injective

/-- Adding a coordinate is not surjective: at a level with at least two intervals in each of the
first `e` directions, in every simplicial degree, some framed tangle in `ℝ^(r+1) × ℝ^e × ℝ^n`
does not lie in the hyperplane `ℝ^r × ℝ^e × ℝ^n`, so that it does not come from a tangle
there. -/
theorem exists_ne_stabilize (r : ℕ) (K : (Fin (e + n) → SimplexCategory)ᵒᵖ)
    (hK : ∀ i : Fin (e + n), (i : ℕ) < e → 1 ≤ (K.unop i).len) (L : SimplexCategoryᵒᵖ) :
    ∃ τ : ((Tang (r + 1) e n).obj K).obj L, ∀ σ : ((Tang r e n).obj K).obj L,
      ((stabilize r e n).app K).app L σ ≠ τ := by
  obtain ⟨τ, hτ⟩ := exists_fibre_eq_sheets
    ({((Pi.single (Fin.last r) 1 : Fin (r + 1) → ℝ), (0 : Fin e → ℝ))} : Set _)
    (Set.finite_singleton _) (by simp) n K L
  refine ⟨τ, fun σ h => ?_⟩
  let s : ExtSimplex L.unop.len := ExtSimplex.vertex 0
  let v : EuclideanSpace ℝ (Fin (r + 1) ⊕ Fin (e + n)) := WithLp.toLp 2
    (Sum.elim (Pi.single (Fin.last r) 1) fun i => if (i : ℕ) < e then 0 else -2)
  have hv : v ∈ fibre τ.M s := by
    rw [hτ]
    refine ⟨?_, fun i => ?_⟩
    · refine Prod.ext rfl (funext fun b => ?_)
      simp [v]
    · have hlen : (0 : ℝ) ≤ ((K.unop i).len : ℝ) := Nat.cast_nonneg _
      by_cases hi : (i : ℕ) < e
      · have h1 : (1 : ℝ) ≤ ((K.unop i).len : ℝ) := by exact_mod_cast hK i hi
        simp only [v, Sum.elim_inr, if_pos hi]
        constructor <;> linarith
      · simp only [v, Sum.elim_inr, if_neg hi]
        constructor <;> linarith
  rw [← h] at hv
  have h0 : v (Sum.inl (Fin.last r)) = 0 := hv.2
  simp [v] at h0

/-! ### Translations and juxtaposition -/

/-- The translation by a vector `a` of `ℝ^r`, a map of multi-simplicial spaces from the framed
tangles in `ℝ^r × ℝ^e × ℝ^n` to themselves: the manifold of a family is translated by `a` in the
`ℝ^r` direction, and the framing is carried along.  The naturality squares say that this
commutes with all structure maps. -/
noncomputable def translate (a : Fin r → ℝ) : Tang r e n ⟶ Tang r e n where
  app K :=
    { app := fun L => TypeCat.ofHom (TangSimplex.translate a)
      naturality := fun L L' f => by
        ext σ : 3
        exact TangSimplex.translate_spatial a f.unop.toOrderHom σ }
  naturality K K' g := by
    ext L σ : 4
    exact TangSimplex.translate_reindex a (fun i => (g.unop i).toOrderHom) σ

/-- A translation keeps the intervals and translates the manifold: a point lies in the manifold
of the translate by `a` exactly when the point with `a` subtracted from its `ℝ^r` component lies
in the given manifold. -/
theorem mem_translate_M_iff (a : Fin r → ℝ) (K : (Fin (e + n) → SimplexCategory)ᵒᵖ)
    (L : SimplexCategoryᵒᵖ) (σ : ((Tang r e n).obj K).obj L)
    (x : Total r (e + n) L.unop.len) :
    (((translate a).app K).app L σ).I = σ.I ∧
      (x ∈ (((translate a).app K).app L σ).M ↔ (x.1 - a, x.2) ∈ σ.M) :=
  ⟨rfl, Iff.rfl⟩

/-- A translation carries the framing along: the plane of the translate by `a` at a point `v`
and a time `t` is the plane of the given tangle at the point `v - (a, 0)` and the time `t`. -/
theorem translate_framing (a : Fin r → ℝ) (K : (Fin (e + n) → SimplexCategory)ᵒᵖ)
    (L : SimplexCategoryᵒᵖ) (σ : ((Tang r e n).obj K).obj L) (s : ExtSimplex L.unop.len)
    (v : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)))
    (hv : v ∈ fibre (((translate a).app K).app L σ).M s)
    (hv' : v - WithLp.toLp 2 (Sum.elim a 0) ∈ fibre σ.M s) (t : unitInterval) :
    ((((translate a).app K).app L σ).framing s).toFun ⟨v, hv⟩ t =
      (σ.framing s).toFun ⟨v - WithLp.toLp 2 (Sum.elim a 0), hv'⟩ t :=
  TangSimplex.framing_congr_point σ s (sub_eq_add_neg v _).symm _ hv' t

/-- The translation by zero is the identity, and the translation by `a + b` is the translation by
`a` followed by the translation by `b`: the vectors of `ℝ^r` act on the framed tangles. -/
theorem translate_zero_add (a b : Fin r → ℝ) :
    translate (0 : Fin r → ℝ) = 𝟙 (Tang r e n) ∧
      translate (a + b) = (translate a ≫ translate b : Tang r e n ⟶ Tang r e n) := by
  constructor
  · ext K L σ : 6
    exact TangSimplex.translate_zero σ
  · ext K L σ : 6
    exact (TangSimplex.translate_translate a b σ).symm

/-- The family `ρ` of framed tangles is the union of the families `σ` and `τ`: the three have the
same intervals, the manifold of `ρ` is the union of the manifolds of `σ` and `τ`, and the framing
of `ρ` restricts to the framing of `σ` and to the framing of `τ`. -/
def IsUnion {K : (Fin (e + n) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (ρ σ τ : ((Tang r e n).obj K).obj L) : Prop :=
  σ.I = ρ.I ∧ τ.I = ρ.I ∧ ρ.M = σ.M ∪ τ.M ∧
    (∀ s v (hv : v ∈ fibre σ.M s) (hv' : v ∈ fibre ρ.M s) t,
      (ρ.framing s).toFun ⟨v, hv'⟩ t = (σ.framing s).toFun ⟨v, hv⟩ t) ∧
    ∀ s v (hv : v ∈ fibre τ.M s) (hv' : v ∈ fibre ρ.M s) t,
      (ρ.framing s).toFun ⟨v, hv'⟩ t = (τ.framing s).toFun ⟨v, hv⟩ t

/-- Juxtaposition.  Two families of framed tangles with the same intervals and disjoint manifolds
have exactly one union. -/
theorem existsUnique_isUnion (K : (Fin (e + n) → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
    (σ τ : ((Tang r e n).obj K).obj L) (hI : τ.I = σ.I) (hd : Disjoint σ.M τ.M) :
    ∃! ρ : ((Tang r e n).obj K).obj L, IsUnion ρ σ τ := by
  obtain ⟨ρ, ⟨h1, h2, h3, h4⟩, huniq⟩ := TangSimplex.existsUnique_union σ τ hI hd
  refine ⟨ρ, ⟨h1.symm, hI.trans h1.symm, h2, h3, h4⟩, ?_⟩
  rintro ρ' ⟨h1', -, h2', h3', h4'⟩
  exact huniq ρ' ⟨h1'.symm, h2', h3', h4'⟩

/-- Juxtaposition commutes with the structure maps: the images of a union under a map of `Δ` in
the spatial direction and under a map of `Δ^(e+n)` are the unions of the images. -/
theorem isUnion_map (K : (Fin (e + n) → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
    (ρ σ τ : ((Tang r e n).obj K).obj L) (h : IsUnion ρ σ τ) :
    (∀ {L' : SimplexCategoryᵒᵖ} (f : L ⟶ L'),
      IsUnion (((Tang r e n).obj K).map f ρ) (((Tang r e n).obj K).map f σ)
        (((Tang r e n).obj K).map f τ)) ∧
    ∀ {K' : (Fin (e + n) → SimplexCategory)ᵒᵖ} (g : K ⟶ K'),
      IsUnion (((Tang r e n).map g).app L ρ) (((Tang r e n).map g).app L σ)
        (((Tang r e n).map g).app L τ) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun {L'} f => ⟨?_, ?_, ?_, ?_, ?_⟩, fun {K'} g => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · exact congrArg (fun I i => IntSimplex.spatial f.unop.toOrderHom (I i)) h1
  · exact congrArg (fun I i => IntSimplex.spatial f.unop.toOrderHom (I i)) h2
  · exact congrArg (fun M => Total.map f.unop.toOrderHom ⁻¹' M) h3
  · exact fun s v hv hv' t => h4 (ExtSimplex.map f.unop.toOrderHom s) v hv hv' t
  · exact fun s v hv hv' t => h5 (ExtSimplex.map f.unop.toOrderHom s) v hv hv' t
  · exact congrArg (fun I i => IntSimplex.reindex ((g.unop i).toOrderHom) (I i)) h1
  · exact congrArg (fun I i => IntSimplex.reindex ((g.unop i).toOrderHom) (I i)) h2
  · change ρ.M ∩ Prod.snd ⁻¹' boxFamily (fun i => (ρ.I i).reindex (g.unop i).toOrderHom) =
      σ.M ∩ Prod.snd ⁻¹' boxFamily (fun i => (σ.I i).reindex (g.unop i).toOrderHom) ∪
        τ.M ∩ Prod.snd ⁻¹' boxFamily (fun i => (τ.I i).reindex (g.unop i).toOrderHom)
    rw [h1, h2, h3, Set.union_inter_distrib_right]
  · exact fun s v hv hv' t => h4 s v hv.1 hv'.1 t
  · exact fun s v hv hv' t => h5 s v hv.1 hv'.1 t

/-- Juxtaposition is commutative: the union of `σ` and `τ` is the union of `τ` and `σ`. -/
theorem isUnion_comm (K : (Fin (e + n) → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
    (ρ σ τ : ((Tang r e n).obj K).obj L) (h : IsUnion ρ σ τ) : IsUnion ρ τ σ :=
  ⟨h.2.1, h.1, by rw [h.2.2.1, Set.union_comm], h.2.2.2.2, h.2.2.2.1⟩

/-- Tangles can be moved apart.  For `r ≥ 1`, two families of framed tangles in
`ℝ^r × ℝ^e × ℝ^n` of the same level and degree have disjoint manifolds after a translation of the
second; with the same intervals, they can then be juxtaposed. -/
theorem exists_disjoint_translate (hr : 0 < r) (K : (Fin (e + n) → SimplexCategory)ᵒᵖ)
    (L : SimplexCategoryᵒᵖ) (σ τ : ((Tang r e n).obj K).obj L) :
    ∃ a : Fin r → ℝ, Disjoint σ.M (((translate a).app K).app L τ).M :=
  TangSimplex.exists_disjoint_translate hr σ τ

/-- The product of two tangles.  For `r ≥ 1`, two families of framed tangles in
`ℝ^r × ℝ^e × ℝ^n` with the same intervals can be juxtaposed: the first and some translate of the
second have a union. -/
theorem exists_isUnion_translate (hr : 0 < r) (K : (Fin (e + n) → SimplexCategory)ᵒᵖ)
    (L : SimplexCategoryᵒᵖ) (σ τ : ((Tang r e n).obj K).obj L) (hI : τ.I = σ.I) :
    ∃ (a : Fin r → ℝ) (ρ : ((Tang r e n).obj K).obj L),
      IsUnion ρ σ (((translate a).app K).app L τ) := by
  obtain ⟨a, ha⟩ := exists_disjoint_translate hr K L σ τ
  obtain ⟨ρ, hρ, -⟩ := existsUnique_isUnion K L σ (((translate a).app K).app L τ) hI ha
  exact ⟨a, ρ, hρ⟩

/-- No room in a point.  For `r = 0` the only translation is the identity, so that a tangle which
is not empty cannot be moved off itself: the framed tangles in `ℝ^0 × ℝ^e × ℝ^n` have no
juxtaposition, and the hypothesis `r ≥ 1` above cannot be dropped. -/
theorem not_disjoint_translate_self (K : (Fin (e + n) → SimplexCategory)ᵒᵖ)
    (L : SimplexCategoryᵒᵖ) (σ : ((Tang 0 e n).obj K).obj L) (hσ : σ.M.Nonempty)
    (a : Fin 0 → ℝ) : ¬ Disjoint σ.M (((translate a).app K).app L σ).M := by
  obtain rfl : a = 0 := Subsingleton.elim _ _
  have h : ((translate (0 : Fin 0 → ℝ)).app K).app L σ = σ := TangSimplex.translate_zero σ
  rw [h, disjoint_self, Set.bot_eq_empty]
  exact hσ.ne_empty

/-! ### Paths of tangles -/

/-- Translations are joined to the identity.  Every vertex `σ` of a level of the space of framed
tangles is joined to its translate by a vector `a` of `ℝ^r` by an edge: a family of framed
tangles over the extended `1`-simplex whose face at the vertex `0` is `σ` and whose face at the
vertex `1` is the translate of `σ`.  The family moves `σ` along the segment from `0` to `a`. -/
theorem exists_edge_translate (a : Fin r → ℝ) (K : (Fin (e + n) → SimplexCategory)ᵒᵖ)
    (σ : ((Tang r e n).obj K) _⦋0⦌) :
    ∃ ρ : ((Tang r e n).obj K) _⦋1⦌,
      ((Tang r e n).obj K).map (SimplexCategory.δ 1).op ρ = σ ∧
        ((Tang r e n).obj K).map (SimplexCategory.δ 0).op ρ = ((translate a).app K).app _ σ := by
  have h1 : ((SimplexCategory.δ 1 : ⦋0⦌ ⟶ ⦋1⦌).toOrderHom : Fin 1 → Fin 2) = fun _ => 0 := by
    funext x
    fin_cases x
    rfl
  have h0 : ((SimplexCategory.δ 0 : ⦋0⦌ ⟶ ⦋1⦌).toOrderHom : Fin 1 → Fin 2) = fun _ => 1 := by
    funext x
    fin_cases x
    rfl
  obtain ⟨h2, h3⟩ := TangSimplex.moving_spatial a σ
  refine ⟨(TangSimplex.spatial (fun _ => 0) σ).moving a (1 : Fin 2), ?_, ?_⟩
  · change TangSimplex.spatial (SimplexCategory.δ 1 : ⦋0⦌ ⟶ ⦋1⦌).toOrderHom _ = σ
    rw [h1]
    exact h2
  · change TangSimplex.spatial (SimplexCategory.δ 0 : ⦋0⦌ ⟶ ⦋1⦌).toOrderHom _ = _
    rw [h0]
    exact h3

/-- A path of configurations.  With no box direction, where the vertices of the space of framed
tangles of dimension zero are the finite subsets of `ℝ^r`, the origin and any point `a` of `ℝ^r`
are joined by an edge: its face at the vertex `0` has the fibre `{0}` and its face at the vertex
`1` has the fibre `{a}`. -/
theorem exists_edge_of_points (a : Fin r → ℝ) (K : (Fin (0 + 0) → SimplexCategory)ᵒᵖ) :
    ∃ ρ : ((Tang r 0 0).obj K) _⦋1⦌,
      fibre (((Tang r 0 0).obj K).map (SimplexCategory.δ 1).op ρ).M (ExtSimplex.vertex 0) =
          {0} ∧
        fibre (((Tang r 0 0).obj K).map (SimplexCategory.δ 0).op ρ).M (ExtSimplex.vertex 0) =
          {WithLp.toLp 2 (Sum.elim a 0)} := by
  obtain ⟨σ, -, hσ⟩ := (bijOn_fibre r K).surjOn (Set.finite_singleton
    (0 : EuclideanSpace ℝ (Fin r ⊕ Fin (0 + 0))))
  obtain ⟨ρ, hρ1, hρ0⟩ := exists_edge_translate a K σ
  refine ⟨ρ, ?_, ?_⟩
  · rw [hρ1]
    exact hσ
  · rw [hρ0]
    ext v
    have h : v ∈ fibre (((translate a).app K).app _ σ).M (ExtSimplex.vertex 0) ↔
        v - WithLp.toLp 2 (Sum.elim a 0) ∈ fibre σ.M (ExtSimplex.vertex 0) := by
      rw [sub_eq_add_neg]
      exact Set.ext_iff.1 (fibre_translate a σ.M (ExtSimplex.vertex 0)) v
    have hσ' : fibre σ.M (ExtSimplex.vertex 0) = {0} := hσ
    rw [h, hσ', Set.mem_singleton_iff, Set.mem_singleton_iff, sub_eq_zero]

/-- Simplices of configurations.  Let `γ j`, for `j < m`, be smooth maps from `ℝ^(l+1)` to `ℝ^r`
that are bounded on the extended simplex and have pairwise different values at each of its
points.  Then the configurations `{γ 0 s, …, γ (m - 1) s}` are the fibres of an `l`-simplex of
the space of framed tangles of dimension zero in `ℝ^r`, with no box direction: the smooth
singular simplices of the spaces of configurations of points of `ℝ^r` are simplices of this
space, not only its vertices. -/
theorem exists_fibre_eq_range (K : (Fin (0 + 0) → SimplexCategory)ᵒᵖ) (l m : ℕ)
    (γ : Fin m → (Fin (l + 1) → ℝ) → Fin r → ℝ) (hγ : ∀ j, ContDiff ℝ ∞ (γ j))
    (hb : ∀ j, ∃ C, ∀ s : ExtSimplex l, ‖γ j s.1‖ ≤ C)
    (hne : ∀ i j, i ≠ j → ∀ s : ExtSimplex l, γ i s.1 ≠ γ j s.1) :
    ∃ σ : ((Tang r 0 0).obj K).obj (op ⦋l⦌), ∀ s : ExtSimplex l,
      fibre σ.M s = Set.range fun j =>
        (WithLp.toLp 2 (Sum.elim (γ j s.1) 0) : EuclideanSpace ℝ (Fin r ⊕ Fin (0 + 0))) :=
  TangSimplex.exists_fibre_eq_range _ γ hγ hb hne

/-! ### The little disks: rectilinear embeddings -/

/-- The scaling of `ℝ^r` by a factor `c > 0`, a map of multi-simplicial spaces from the framed
tangles in `ℝ^r × ℝ^e × ℝ^n` to themselves: the manifold of a family is scaled by `c` in the
`ℝ^r` direction, and the framing is carried along.  The naturality squares say that this
commutes with all structure maps. -/
noncomputable def scale (c : ℝ) (hc : 0 < c) : Tang r e n ⟶ Tang r e n where
  app K :=
    { app := fun L => TypeCat.ofHom (TangSimplex.scale c hc.ne')
      naturality := fun L L' f => by
        ext σ : 3
        exact TangSimplex.scale_spatial c hc.ne' f.unop.toOrderHom σ }
  naturality K K' g := by
    ext L σ : 4
    exact TangSimplex.scale_reindex c hc.ne' (fun i => (g.unop i).toOrderHom) σ

/-- The rectilinear map `x ↦ c • x + a` of `ℝ^r`, with `c > 0`, as a map of multi-simplicial
spaces from the framed tangles in `ℝ^r × ℝ^e × ℝ^n` to themselves: the scaling by `c` followed
by the translation by `a`. -/
noncomputable def rect (c : ℝ) (hc : 0 < c) (a : Fin r → ℝ) : Tang r e n ⟶ Tang r e n :=
  scale c hc ≫ translate a

/-- A rectilinear map keeps the intervals and moves the manifold: a point lies in the manifold of
the image under `x ↦ c • x + a` exactly when the point with its `ℝ^r` component `x` replaced by
`c⁻¹ • (x - a)` lies in the given manifold. -/
theorem mem_rect_M_iff (c : ℝ) (hc : 0 < c) (a : Fin r → ℝ)
    (K : (Fin (e + n) → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
    (σ : ((Tang r e n).obj K).obj L) (x : Total r (e + n) L.unop.len) :
    (((rect c hc a).app K).app L σ).I = σ.I ∧
      (x ∈ (((rect c hc a).app K).app L σ).M ↔ (c⁻¹ • (x.1 - a), x.2) ∈ σ.M) :=
  ⟨rfl, Iff.rfl⟩

/-- A rectilinear map carries the framing along.  The image under `x ↦ c • x + a` of a manifold
has, at the image of a point, the normal vectors `u` for which the vector with the `ℝ^r`
components of `u` multiplied by `c` is normal to the given manifold at that point; accordingly a
vector `u` lies in the plane of the image tangle at a point `v` and a time `t` exactly when the
vector with its `ℝ^r` components multiplied by `c` lies in the plane of the given tangle at the
point that is carried to `v`, at the time `t`. -/
theorem mem_rect_framing_iff (c : ℝ) (hc : 0 < c) (a : Fin r → ℝ)
    (K : (Fin (e + n) → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
    (σ : ((Tang r e n).obj K).obj L) (s : ExtSimplex L.unop.len)
    (v : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)))
    (hv : v ∈ fibre (((rect c hc a).app K).app L σ).M s)
    (hv' : (WithLp.toLp 2 (Sum.elim (fun i => c⁻¹ * (v (Sum.inl i) - a i))
      fun j => v (Sum.inr j)) : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))) ∈ fibre σ.M s)
    (t : unitInterval) (u : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))) :
    u ∈ (((((rect c hc a).app K).app L σ).framing s).toFun ⟨v, hv⟩ t).toSubmodule ↔
      (WithLp.toLp 2 (Sum.elim (fun i => c * u (Sum.inl i)) fun j => u (Sum.inr j)) :
        EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))) ∈
          ((σ.framing s).toFun ⟨_, hv'⟩ t).toSubmodule := by
  have h0 : (scaleV r (e + n) c hc.ne').symm (v + -inlVec (e + n) a) =
      WithLp.toLp 2 (Sum.elim (fun i => c⁻¹ * (v (Sum.inl i) - a i)) fun j => v (Sum.inr j)) := by
    ext i
    rcases i with i | j
    · simp [inlVec, sub_eq_add_neg, mul_add]
    · simp [inlVec]
  have hv₁ : v + -inlVec (e + n) a ∈ fibre (TangSimplex.scale c hc.ne' σ).M s :=
    (fibre_translate a _ s).subset hv
  have hv₂ : (scaleV r (e + n) c hc.ne').symm (v + -inlVec (e + n) a) ∈ fibre σ.M s := hv₁
  have h1 := TangSimplex.mem_scale_framing_iff c hc.ne' σ s _ hv₁ t u
  rw [σ.framing_congr_point s h0 hv₂ hv' t] at h1
  exact h1

/-- The rectilinear maps act: the map `x ↦ 1 • x + 0` acts as the identity, and the image under
`x ↦ c • x + a` followed by the image under `x ↦ c' • x + a'` is the image under their composite
`x ↦ (c' * c) • x + (c' • a + a')`. -/
theorem rect_one_zero_comp (c c' : ℝ) (hc : 0 < c) (hc' : 0 < c') (a a' : Fin r → ℝ) :
    rect 1 one_pos (0 : Fin r → ℝ) = 𝟙 (Tang r e n) ∧
      (rect c hc a ≫ rect c' hc' a' : Tang r e n ⟶ Tang r e n) =
        rect (c' * c) (mul_pos hc' hc) (c' • a + a') := by
  constructor
  · ext K L σ : 6
    exact (TangSimplex.translate_zero _).trans (TangSimplex.scale_one σ)
  · ext K L σ : 6
    exact ((congrArg (TangSimplex.translate a')
      (TangSimplex.scale_translate c' hc'.ne' a _)).trans
        (TangSimplex.translate_translate _ _ _)).trans
          (congrArg _ (TangSimplex.scale_scale c c' hc.ne' hc'.ne' σ))

/-- The open disk of `ℝ^r` with the centre `a` and the radius `c`, for the Euclidean distance. -/
def disk (c : ℝ) (a : Fin r → ℝ) : Set (Fin r → ℝ) :=
  {x | ∑ i, (x i - a i) ^ 2 < c ^ 2}

/-- The family `σ` of framed tangles lies over the subset `U` of `ℝ^r`: the `ℝ^r` component of
every point of its manifold lies in `U`. -/
def LiesOver {K : (Fin (e + n) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (U : Set (Fin r → ℝ)) (σ : ((Tang r e n).obj K).obj L) : Prop :=
  ∀ x ∈ σ.M, x.1 ∈ U

/-- The rectilinear map `x ↦ c • x + a` carries the tangles in the open unit disk to the tangles
in the little disk with the centre `a` and the radius `c`, and only those: the image of a family
lies over the little disk exactly when the family lies over the unit disk. -/
theorem liesOver_rect_iff (c : ℝ) (hc : 0 < c) (a : Fin r → ℝ)
    (K : (Fin (e + n) → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
    (σ : ((Tang r e n).obj K).obj L) :
    LiesOver (disk c a) (((rect c hc a).app K).app L σ) ↔ LiesOver (disk 1 0) σ := by
  have key : ∀ y : Fin r → ℝ, ∑ i, ((c • y + a) i - a i) ^ 2 = c ^ 2 * ∑ i, (y i - 0) ^ 2 := by
    intro y
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hc2 : 0 < c ^ 2 := pow_pos hc 2
  constructor
  · intro h y hy
    have hx : ((c • y.1 + a, y.2) : Total r (e + n) L.unop.len) ∈
        (((rect c hc a).app K).app L σ).M := by
      change (c⁻¹ • (c • y.1 + a - a), y.2) ∈ σ.M
      rw [add_sub_cancel_right, inv_smul_smul₀ hc.ne']
      exact hy
    have h1 : ∑ i, ((c • y.1 + a) i - a i) ^ 2 < c ^ 2 := h _ hx
    rw [key] at h1
    change ∑ i, (y.1 i - 0) ^ 2 < 1 ^ 2
    nlinarith
  · intro h x hx
    have h1 : ∑ i, ((c⁻¹ • (x.1 - a)) i - 0) ^ 2 < 1 ^ 2 := h _ hx
    have h2 := key (c⁻¹ • (x.1 - a))
    rw [smul_inv_smul₀ hc.ne', sub_add_cancel] at h2
    change ∑ i, (x.1 i - a i) ^ 2 < c ^ 2
    rw [h2]
    nlinarith

/-- Tangles in `ℝ^r` and tangles in the open unit disk.  Every family of framed tangles lies over
the open unit disk after a rescaling of `ℝ^r`: up to the rescalings, the tangles in `ℝ^r` are the
tangles in the open unit disk. -/
theorem exists_liesOver_rect (K : (Fin (e + n) → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
    (σ : ((Tang r e n).obj K).obj L) :
    ∃ (c : ℝ) (hc : 0 < c), LiesOver (disk 1 0) (((rect c hc 0).app K).app L σ) := by
  obtain ⟨c, hc, h⟩ := TangSimplex.exists_scale_sum_sq_lt_one σ
  refine ⟨c, hc, fun x hx => ?_⟩
  have hx' : (c⁻¹ • (x.1 - 0), x.2) ∈ σ.M := hx
  rw [sub_zero] at hx'
  have h1 := h x hx'
  change ∑ i, (x.1 i - (0 : Fin r → ℝ) i) ^ 2 < 1 ^ 2
  simpa using h1

/-- The family `τ` of framed tangles is the union of the finite family `σ` of families: all have
the same intervals, the manifold of `τ` is the union of the manifolds of the members of `σ`, and
the framing of `τ` restricts to the framing of each member. -/
def IsUnionOf {m : ℕ} {K : (Fin (e + n) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (τ : ((Tang r e n).obj K).obj L) (σ : Fin m → ((Tang r e n).obj K).obj L) : Prop :=
  (∀ j, (σ j).I = τ.I) ∧ τ.M = ⋃ j, (σ j).M ∧
    ∀ j s v (hv : v ∈ fibre (σ j).M s) (hv' : v ∈ fibre τ.M s) t,
      (τ.framing s).toFun ⟨v, hv'⟩ t = ((σ j).framing s).toFun ⟨v, hv⟩ t

/-- The union of a family of two members is the union of the two. -/
theorem isUnionOf_pair_iff (K : (Fin (e + n) → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
    (ρ σ τ : ((Tang r e n).obj K).obj L) : IsUnionOf ρ ![σ, τ] ↔ IsUnion ρ σ τ := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1 0, h1 1, ?_, fun s v hv hv' t => h3 0 s v hv hv' t,
      fun s v hv hv' t => h3 1 s v hv hv' t⟩
    rw [h2]
    ext x
    simp [Fin.exists_fin_two]
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨fun j => ?_, ?_, fun j => ?_⟩
    · fin_cases j
      · exact h1
      · exact h2
    · rw [h3]
      ext x
      simp [Fin.exists_fin_two]
    · fin_cases j
      · exact h4
      · exact h5

/-- Unions of finite families commute with the structure maps: the images of a union under a map
of `Δ` in the spatial direction and under a map of `Δ^(e+n)` are the unions of the images. -/
theorem isUnionOf_map {m : ℕ} (K : (Fin (e + n) → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
    (τ : ((Tang r e n).obj K).obj L) (σ : Fin m → ((Tang r e n).obj K).obj L)
    (h : IsUnionOf τ σ) :
    (∀ {L' : SimplexCategoryᵒᵖ} (f : L ⟶ L'),
      IsUnionOf (((Tang r e n).obj K).map f τ) fun j => ((Tang r e n).obj K).map f (σ j)) ∧
    ∀ {K' : (Fin (e + n) → SimplexCategory)ᵒᵖ} (g : K ⟶ K'),
      IsUnionOf (((Tang r e n).map g).app L τ) fun j => ((Tang r e n).map g).app L (σ j) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun {L'} f => ⟨fun j => ?_, ?_, ?_⟩, fun {K'} g => ⟨fun j => ?_, ?_, ?_⟩⟩
  · exact congrArg (fun I i => IntSimplex.spatial f.unop.toOrderHom (I i)) (h1 j)
  · change Total.map f.unop.toOrderHom ⁻¹' τ.M = ⋃ j, Total.map f.unop.toOrderHom ⁻¹' (σ j).M
    rw [h2, Set.preimage_iUnion]
  · exact fun j s v hv hv' t => h3 j (ExtSimplex.map f.unop.toOrderHom s) v hv hv' t
  · exact congrArg (fun I i => IntSimplex.reindex ((g.unop i).toOrderHom) (I i)) (h1 j)
  · change τ.M ∩ Prod.snd ⁻¹' boxFamily (fun i => (τ.I i).reindex (g.unop i).toOrderHom) =
      ⋃ j, (σ j).M ∩ Prod.snd ⁻¹' boxFamily (fun i => ((σ j).I i).reindex (g.unop i).toOrderHom)
    simp only [h1]
    rw [h2, Set.iUnion_inter]
  · exact fun j s v hv hv' t => h3 j s v hv.1 hv'.1 t

/-- The action of the little disks.  Let `m` little disks in the open unit disk of `ℝ^r`, with
the centres `a j` and the radii `c j`, be pairwise disjoint, and let `σ j` be `m` families of
framed tangles with the same intervals `I` that lie over the open unit disk.  Then the images of
the `σ j` under the rectilinear maps `x ↦ c j • x + a j` have exactly one union with the
intervals `I`, and this union lies over the open unit disk again: a rectilinear embedding of `m`
copies of the open unit disk in the open unit disk sends `m` tangles to one tangle. -/
theorem existsUnique_isUnionOf_rect {m : ℕ} (c : Fin m → ℝ) (hc : ∀ j, 0 < c j)
    (a : Fin m → Fin r → ℝ)
    (hd : ∀ i j, i ≠ j → Disjoint (disk (c i) (a i)) (disk (c j) (a j)))
    (hsub : ∀ j, disk (c j) (a j) ⊆ disk 1 0)
    (K : (Fin (e + n) → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
    (σ : Fin m → ((Tang r e n).obj K).obj L)
    (I : ∀ i : Fin (e + n), IntSimplex (K.unop i).len L.unop.len) (hI : ∀ j, (σ j).I = I)
    (hσ : ∀ j, LiesOver (disk 1 0) (σ j)) :
    (∃! τ : ((Tang r e n).obj K).obj L, τ.I = I ∧
      IsUnionOf τ fun j => ((rect (c j) (hc j) (a j)).app K).app L (σ j)) ∧
    ∀ τ : ((Tang r e n).obj K).obj L,
      IsUnionOf τ (fun j => ((rect (c j) (hc j) (a j)).app K).app L (σ j)) →
        LiesOver (disk 1 0) τ := by
  have hover : ∀ j, LiesOver (disk (c j) (a j)) (((rect (c j) (hc j) (a j)).app K).app L (σ j)) :=
    fun j => (liesOver_rect_iff (c j) (hc j) (a j) K L (σ j)).2 (hσ j)
  constructor
  · obtain ⟨τ, ⟨h1, h2, h3⟩, huniq⟩ := TangSimplex.existsUnique_iUnion I
      (fun j => ((rect (c j) (hc j) (a j)).app K).app L (σ j)) hI fun i j hij =>
        Set.disjoint_left.2 fun x hx hx' =>
          Set.disjoint_left.1 (hd i j hij) (hover i x hx) (hover j x hx')
    refine ⟨τ, ⟨h1, fun j => (hI j).trans h1.symm, h2, h3⟩, ?_⟩
    rintro τ' ⟨h1', -, h2', h3'⟩
    exact huniq τ' ⟨h1', h2', h3'⟩
  · rintro τ ⟨-, h2, -⟩ x hx
    rw [h2] at hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hx
    exact hsub j (hover j x hj)

/-- Room for two.  For `r ≥ 1` the open unit disk of `ℝ^r` contains two disjoint little disks:
those with the radius `1/4` and the centres `(1/2, 0, …, 0)` and `(-1/2, 0, …, 0)`. -/
theorem disjoint_disk_quarter (hr : 0 < r) :
    Disjoint (disk (1 / 4) (Pi.single (⟨0, hr⟩ : Fin r) (1 / 2)))
        (disk (1 / 4) (Pi.single (⟨0, hr⟩ : Fin r) (-(1 / 2)))) ∧
      disk (1 / 4) (Pi.single (⟨0, hr⟩ : Fin r) (1 / 2)) ⊆ disk 1 0 ∧
        disk (1 / 4) (Pi.single (⟨0, hr⟩ : Fin r) (-(1 / 2))) ⊆ disk 1 0 := by
  have key : ∀ (b : ℝ) (x : Fin r → ℝ),
      ∑ i, (x i - (Pi.single (⟨0, hr⟩ : Fin r) b : Fin r → ℝ) i) ^ 2 =
        (x ⟨0, hr⟩ - b) ^ 2 + ∑ i ∈ Finset.univ.erase (⟨0, hr⟩ : Fin r), x i ^ 2 := by
    intro b x
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hr⟩ : Fin r))]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i hi => ?_)
    · simp
    · simp [Finset.ne_of_mem_erase hi]
  have key0 : ∀ x : Fin r → ℝ, ∑ i, (x i - (0 : Fin r → ℝ) i) ^ 2 =
      x ⟨0, hr⟩ ^ 2 + ∑ i ∈ Finset.univ.erase (⟨0, hr⟩ : Fin r), x i ^ 2 := by
    intro x
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hr⟩ : Fin r))]
    simp
  have hnn : ∀ x : Fin r → ℝ, 0 ≤ ∑ i ∈ Finset.univ.erase (⟨0, hr⟩ : Fin r), x i ^ 2 :=
    fun x => Finset.sum_nonneg fun i _ => sq_nonneg _
  refine ⟨Set.disjoint_left.2 fun x hx hx' => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have h1 : ∑ i, (x i - (Pi.single (⟨0, hr⟩ : Fin r) (1 / 2 : ℝ) : Fin r → ℝ) i) ^ 2 <
        (1 / 4) ^ 2 := hx
    have h2 : ∑ i, (x i - (Pi.single (⟨0, hr⟩ : Fin r) (-(1 / 2) : ℝ) : Fin r → ℝ) i) ^ 2 <
        (1 / 4) ^ 2 := hx'
    rw [key] at h1 h2
    nlinarith [hnn x]
  · have h1 : ∑ i, (x i - (Pi.single (⟨0, hr⟩ : Fin r) (1 / 2 : ℝ) : Fin r → ℝ) i) ^ 2 <
        (1 / 4) ^ 2 := hx
    change ∑ i, (x i - (0 : Fin r → ℝ) i) ^ 2 < 1 ^ 2
    rw [key] at h1
    rw [key0]
    nlinarith [hnn x]
  · have h1 : ∑ i, (x i - (Pi.single (⟨0, hr⟩ : Fin r) (-(1 / 2) : ℝ) : Fin r → ℝ) i) ^ 2 <
        (1 / 4) ^ 2 := hx
    change ∑ i, (x i - (0 : Fin r → ℝ) i) ^ 2 < 1 ^ 2
    rw [key] at h1
    rw [key0]
    nlinarith [hnn x]

/-- The little disks act on the origin.  For `m` pairwise disjoint little disks in the open unit
disk of `ℝ^r`, with the centres `a j` and the radii `c j`, the union of the images under the
rectilinear maps `x ↦ c j • x + a j` of `m` copies of the origin, spread out over the cube
`(-3, -1)^n`, is the configuration of the centres of the disks, spread out over the same cube:
the objects given by the finite subsets of the open unit disk are the products of copies of the
origin. -/
theorem exists_isUnionOf_rect_origin {m : ℕ} (c : Fin m → ℝ) (hc : ∀ j, 0 < c j)
    (a : Fin m → Fin r → ℝ)
    (hd : ∀ i j, i ≠ j → Disjoint (disk (c i) (a i)) (disk (c j) (a j))) (n : ℕ)
    (L : SimplexCategoryᵒᵖ) :
    ∃ σ τ : ((Tang r 0 n).obj (op fun _ => ⦋0⦌)).obj L,
      (∀ s, fibre σ.M s = {v | (∀ i, v (Sum.inl i) = 0) ∧
        ∀ i : Fin (0 + n), -3 < v (Sum.inr i) ∧ v (Sum.inr i) < -1}) ∧
      IsUnionOf τ (fun j => ((rect (c j) (hc j) (a j)).app _).app L σ) ∧
      ∀ s, fibre τ.M s = {v | (∃ j, ∀ i, v (Sum.inl i) = a j i) ∧
        ∀ i : Fin (0 + n), -3 < v (Sum.inr i) ∧ v (Sum.inr i) < -1} := by
  obtain ⟨σ, hσ⟩ := exists_origin r n L
  have hσ1 : LiesOver (disk 1 0) σ := by
    intro x hx
    have hx' : (WithLp.toLp 2 (Sum.elim x.1 x.2.1) : EuclideanSpace ℝ (Fin r ⊕ Fin (0 + n))) ∈
        fibre σ.M x.2.2 := hx
    rw [hσ] at hx'
    have h0 : x.1 = 0 := funext fun i => hx'.1 i
    change ∑ i, (x.1 i - (0 : Fin r → ℝ) i) ^ 2 < 1 ^ 2
    simp [h0]
  have hover : ∀ j, LiesOver (disk (c j) (a j)) (((rect (c j) (hc j) (a j)).app _).app L σ) :=
    fun j => (liesOver_rect_iff (c j) (hc j) (a j) _ L σ).2 hσ1
  obtain ⟨τ, ⟨h1, h2, h3⟩, -⟩ := TangSimplex.existsUnique_iUnion σ.I
    (fun j => ((rect (c j) (hc j) (a j)).app _).app L σ) (fun _ => rfl) fun i j hij =>
      Set.disjoint_left.2 fun x hx hx' =>
        Set.disjoint_left.1 (hd i j hij) (hover i x hx) (hover j x hx')
  refine ⟨σ, τ, hσ, ⟨fun j => h1.symm, h2, h3⟩, fun s => ?_⟩
  ext v
  have hmem : ∀ j, v ∈ fibre (((rect (c j) (hc j) (a j)).app _).app L σ).M s ↔
      (∀ i, v (Sum.inl i) = a j i) ∧
        ∀ i : Fin (0 + n), -3 < v (Sum.inr i) ∧ v (Sum.inr i) < -1 := by
    intro j
    have h4 : v ∈ fibre (((rect (c j) (hc j) (a j)).app _).app L σ).M s ↔
        (WithLp.toLp 2 (Sum.elim (fun i => (c j)⁻¹ * (v (Sum.inl i) - a j i))
          fun i => v (Sum.inr i)) : EuclideanSpace ℝ (Fin r ⊕ Fin (0 + n))) ∈ fibre σ.M s :=
      Iff.rfl
    rw [h4, hσ]
    have h5 : ∀ i, (c j)⁻¹ * (v (Sum.inl i) - a j i) = 0 ↔ v (Sum.inl i) = a j i := fun i => by
      rw [mul_eq_zero, sub_eq_zero]
      exact or_iff_right (inv_ne_zero (hc j).ne')
    simp only [Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr, h5]
  have h6 : v ∈ fibre τ.M s ↔ ∃ j, v ∈ fibre (((rect (c j) (hc j) (a j)).app _).app L σ).M s := by
    change (_ : Total r (0 + n) L.unop.len) ∈ τ.M ↔ _
    rw [h2, Set.mem_iUnion]
    rfl
  rw [h6]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨⟨j, ((hmem j).1 hj).1⟩, ((hmem j).1 hj).2⟩
  · rintro ⟨⟨j, hj⟩, hb⟩
    exact ⟨j, (hmem j).2 ⟨hj, hb⟩⟩

end Sanity

end Tang

end HigherTangle
