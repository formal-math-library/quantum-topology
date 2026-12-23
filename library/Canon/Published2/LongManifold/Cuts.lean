import Canon.CobordismProgram.CobordismCategory
import Canon.Lemmas.Bordism.ExtendedSimplexGeometry

/-!
# Families of long manifolds with cuts

A long manifold is a submanifold of `ℝ^∞ × ℝ` that is proper over the last coordinate, the time.
At a regular value of the time it can be cut along a closed manifold. Smooth families of long
manifolds with a chain of such cuts form the nerve of the sheaf of posets by which Galatius,
Madsen, Tillmann and Weiss compute the classifying space of the cobordism category.

## Main definitions

* `Published2.LongManifold.IsTransverseAt G a`: the time of the family `G` is fibrewise transverse
  to the function `a` of the parameter.
* `Published2.LongManifold.IsCylindricalAt G a`: the family `G` is a product near the times `a`.
* `Published2.LongManifold.LongCuts F E d p l`: families over the extended simplex of dimension
  `l` of long manifolds with `p + 1` ordered cuts, with their pullbacks `LongCuts.spatial` along
  maps of extended simplices and the selections `LongCuts.reindex` of cuts.
* `Published2.LongManifold.LongCuts.IsStraight`: the family is a product near each cut.
-/

namespace Published2.LongManifold

open Bundle CobordismProgram HigherBord

variable {X : Type} {F : Type} {E : X → Type} {d p q l m : ℕ}

/-- A family of manifolds in `ℝ^∞ × ℝ`, recorded by the graph `G` of its structure, has a time
**fibrewise transverse** to the function `a` of the parameter: at each point of each member where
the time has the value of `a`, some tangent vector of that member has a nonzero component in the
direction of time. So the value of `a` at a parameter is a regular value of the time on the member
there, possibly one that is not attained.

See more: gmtw-homotopy-type-cobordism p.9
Convention: the source has a submersion W → X and any function on W; here W is a family in ℝ^∞ × ℝ over an extended simplex, the function is the time, and the tangent vectors of the members are read off the graph of the structure, which records each of them. -/
def IsTransverseAt (G : Set (GraphInf F E 1 l)) (a : ExtSimplex l → ℝ) : Prop :=
  ∀ z ∈ G, graphTime z = a (graphParam z) → ∃ w ∈ G, w.1.1 = z.1.1 ∧ w.1.2.2 0 ≠ 0

/-- A family of manifolds in `ℝ^∞ × ℝ`, recorded by the graph `G` of its structure, is
**cylindrical** at the function `a` of the parameter: for some continuous positive function `ε`
of the parameter its part at the times between `a - ε` and `a + ε` is a product of the interval
with a manifold in `ℝ^∞`, with the structure constant in time. That is, this part is carried to
itself by the translations in time that do not leave the interval.

See more: gmtw-homotopy-type-cobordism p.11
Convention: the source's margin ε is smooth, and there is a smooth positive function below each continuous positive one; the source's W has no structure, and the product has the structure of the objects of the cobordism category. -/
def IsCylindricalAt (G : Set (GraphInf F E 1 l)) (a : ExtSimplex l → ℝ) : Prop :=
  ∃ ε : ExtSimplex l → ℝ, Continuous ε ∧ (∀ s, 0 < ε s) ∧
    ∀ z ∈ G, |graphTime z - a (graphParam z)| < ε (graphParam z) →
      ∀ c : ℝ, |graphTime z + c - a (graphParam z)| < ε (graphParam z) → graphTranslate c z ∈ G

/-- Transversality passes to the pullback along a map of extended simplices. -/
theorem IsTransverseAt.preimage_map {G : Set (GraphInf F E 1 l)} {a : ExtSimplex l → ℝ}
    (h : IsTransverseAt G a) (f : Fin (m + 1) → Fin (l + 1)) :
    IsTransverseAt (GraphInf.map f ⁻¹' G) fun s => a (ExtSimplex.map f s) := by
  intro z hz hza
  obtain ⟨w, hw, hwz, hw0⟩ := h _ hz hza
  have hmap : GraphInf.map f ((z.1.1, w.1.2), w.2) = w := Prod.ext (Prod.ext hwz.symm rfl) rfl
  exact ⟨((z.1.1, w.1.2), w.2), hmap ▸ hw, rfl, hw0⟩

/-- The pullback of a cylindrical family along a map of extended simplices is cylindrical. -/
theorem IsCylindricalAt.preimage_map {G : Set (GraphInf F E 1 l)} {a : ExtSimplex l → ℝ}
    (h : IsCylindricalAt G a) (f : Fin (m + 1) → Fin (l + 1)) :
    IsCylindricalAt (GraphInf.map f ⁻¹' G) fun s => a (ExtSimplex.map f s) := by
  obtain ⟨ε, hε, hpos, h⟩ := h
  exact ⟨_, hε.comp (ExtSimplex.continuous_map f), fun s => hpos _,
    fun z hz hza c hc => h (GraphInf.map f z) hz hza c hc⟩

variable (F E) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)]

/-- A smooth family over the extended simplex of dimension `l` of **long manifolds with `p + 1`
cuts**: a structured family of `d`-manifolds in `ℝ^∞ × ℝ`, proper over all times, with smooth
functions `cut 0 ≤ ⋯ ≤ cut p` of the parameter to each of which the time is fibrewise transverse.
Two of the functions agree on an open set of parameters; as the extended simplex is connected,
they agree everywhere or nowhere (`LongCuts.cut_eq_or_lt`). These are the `p`-simplices of the
nerve of the source's sheaf of posets of manifolds with a regular value, at the extended simplex.

See more: gmtw-homotopy-type-cobordism p.16
See more: gmtw-homotopy-type-cobordism p.14
See more: gmtw-homotopy-type-cobordism p.22
Convention: the parameter manifolds are the extended simplices, at which the source forms representing spaces; the manifolds have a structure with values in E, the source's θ*U_d of p.20. -/
@[ext]
structure LongCuts (d p l : ℕ) where
  /-- The graph of the structure of the family. -/
  graph : Set (GraphInf F E 1 l)
  /-- The manifolds form a structured family, proper over all times. -/
  isFamily : IsStructuredFamily F E d Set.univ graph
  /-- The times of the cuts. -/
  cut : Fin (p + 1) → ExtSimplex l → ℝ
  /-- The times of the cuts vary smoothly. -/
  isSmooth_cut : ∀ i, ExtSimplex.IsSmooth (cut i)
  /-- The cuts are ordered. -/
  monotone_cut : Monotone cut
  /-- Two cuts agree on an open set of parameters. -/
  isOpen_cut_eq : ∀ i j, IsOpen {s | cut i s = cut j s}
  /-- The times of the cuts are regular values. -/
  isTransverseAt : ∀ i, IsTransverseAt graph (cut i)

variable {F E}

namespace LongCuts

/-- The times of the cuts vary continuously. -/
theorem continuous_cut (W : LongCuts F E d p l) (i : Fin (p + 1)) : Continuous (W.cut i) := by
  obtain ⟨G, hG, hGW⟩ := W.isSmooth_cut i
  exact (hG.continuous.comp continuous_subtype_val).congr hGW

/-- Two cuts agree for all parameters, or the earlier one is strictly below for all parameters. -/
theorem cut_eq_or_lt (W : LongCuts F E d p l) {i j : Fin (p + 1)} (h : i ≤ j) :
    W.cut i = W.cut j ∨ ∀ s, W.cut i s < W.cut j s := by
  have hc : IsClopen {s | W.cut i s = W.cut j s} :=
    ⟨isClosed_eq (W.continuous_cut i) (W.continuous_cut j), W.isOpen_cut_eq i j⟩
  have := ExtSimplex.pathConnectedSpace l
  rcases isClopen_iff.1 hc with h₀ | h₁
  · exact .inr fun s => lt_of_le_of_ne (W.monotone_cut h s) fun hs => h₀.le hs
  · exact .inl (funext fun s => h₁.ge trivial)

/-- **Pullback** of a family of long manifolds with cuts along the map of extended simplices of a
map of vertex sets: the member at a parameter is the given member at its image, with its cuts.

See more: gmtw-homotopy-type-cobordism p.8
See more: gmtw-homotopy-type-cobordism p.16 -/
def spatial (f : Fin (m + 1) → Fin (l + 1)) (W : LongCuts F E d p l) : LongCuts F E d p m where
  graph := GraphInf.map f ⁻¹' W.graph
  isFamily := W.isFamily.pullback f
  cut i s := W.cut i (ExtSimplex.map f s)
  isSmooth_cut i := by
    obtain ⟨G, hG, hGW⟩ := W.isSmooth_cut i
    exact ⟨G ∘ ExtSimplex.pushforward f, hG.comp (ExtSimplex.pushforward f).contDiff,
      fun s => hGW (ExtSimplex.map f s)⟩
  monotone_cut _ _ h s := W.monotone_cut h _
  isOpen_cut_eq i j := (W.isOpen_cut_eq i j).preimage (ExtSimplex.continuous_map f)
  isTransverseAt i := (W.isTransverseAt i).preimage_map f

/-- **Selection of cuts** along a monotone map of index sets: the cut with index `i` of the new
family is the cut with index `g i` of the given one, and the manifolds stay. These are the
simplicial operators of the nerve of a poset.

See more: gmtw-homotopy-type-cobordism p.16 -/
def reindex (g : Fin (q + 1) →o Fin (p + 1)) (W : LongCuts F E d p l) : LongCuts F E d q l where
  graph := W.graph
  isFamily := W.isFamily
  cut i := W.cut (g i)
  isSmooth_cut i := W.isSmooth_cut (g i)
  monotone_cut := W.monotone_cut.comp g.monotone
  isOpen_cut_eq i j := W.isOpen_cut_eq (g i) (g j)
  isTransverseAt i := W.isTransverseAt (g i)

/-- A family of long manifolds with cuts is **straight** when it is cylindrical at each of its
cuts, as the families of morphisms of the cobordism category are at their ends.

See more: gmtw-homotopy-type-cobordism p.11
See more: gmtw-homotopy-type-cobordism p.16 -/
def IsStraight (W : LongCuts F E d p l) : Prop :=
  ∀ i, IsCylindricalAt W.graph (W.cut i)

/-- Pullback along the identity changes nothing. -/
theorem spatial_id (W : LongCuts F E d p l) : W.spatial id = W := by
  refine LongCuts.ext (Set.ext fun z => ?_) (funext₂ fun i s => ?_)
  · exact Iff.of_eq (congrArg (· ∈ W.graph) (GraphInf.map_id z))
  · exact congrArg (W.cut i) (ExtSimplex.map_id s)

/-- Pullback along a composite is pullback in two steps. -/
theorem spatial_comp {k : ℕ} (f : Fin (k + 1) → Fin (m + 1)) (g : Fin (m + 1) → Fin (l + 1))
    (W : LongCuts F E d p l) : W.spatial (g ∘ f) = (W.spatial g).spatial f := by
  refine LongCuts.ext (Set.ext fun z => ?_) (funext₂ fun i s => ?_)
  · exact Iff.of_eq (congrArg (· ∈ W.graph) (GraphInf.map_comp f g z))
  · exact congrArg (W.cut i) (ExtSimplex.map_comp f g s)

/-- The pullback of a straight family is straight. -/
theorem IsStraight.spatial {W : LongCuts F E d p l} (h : W.IsStraight)
    (f : Fin (m + 1) → Fin (l + 1)) : (W.spatial f).IsStraight :=
  fun i => (h i).preimage_map f

/-- A straight family stays straight when cuts are selected. -/
theorem IsStraight.reindex {W : LongCuts F E d p l} (h : W.IsStraight)
    (g : Fin (q + 1) →o Fin (p + 1)) : (W.reindex g).IsStraight :=
  fun i => h (g i)

end LongCuts

end Published2.LongManifold
