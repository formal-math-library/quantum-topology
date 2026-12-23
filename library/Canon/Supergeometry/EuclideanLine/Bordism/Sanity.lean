/-
Tests for super Euclidean bordisms of dimension 1|1.
-/
import Canon.Lemmas.Supergeometry.Line.BaseChange
import Canon.Lemmas.Supergeometry.Line.Cancel
import Canon.Lemmas.Supergeometry.Line.CoreBoundary
import Canon.Lemmas.Supergeometry.Line.Direction
import Canon.Lemmas.Supergeometry.Line.Elbow
import Canon.Lemmas.Supergeometry.Line.EmptyObject
import Canon.Lemmas.Supergeometry.Line.GluingUnique
import Canon.Lemmas.Supergeometry.Line.PointMaps
import Canon.Lemmas.Supergeometry.Line.PointSpinor
import Canon.Supergeometry.EuclideanLine.Bordism

/-!
# Tests for super Euclidean bordisms of dimension `1|1`

On the line `ℝ^{1|1}` over a superdomain the point `t = 0` is the core of an object.  The intervals
between this point and another one that does not lie before it are bordisms, they are glued by
multiplying isometries of the line, and different isometries give different intervals.  An elbow,
which runs from two points to nothing, may have length zero.  Points and intervals are pulled back
along morphisms of their parameter spaces.
-/

namespace Supermanifold.LineBordismTests

open TopologicalSpace Set SuperCommAlgebra

variable {p q p' q' : ℕ} {W : Opens (EuclideanSpace ℝ (Fin p))}
  {W' : Opens (EuclideanSpace ℝ (Fin p'))} {S' S : Supermanifold.{0}}
  {g g' g₁ g₂ : LineIsometry ((superDomain p q W).functions ⊤)}

section Object

/-- There are objects with a nonempty core. -/
theorem exists_core_nonempty : ∃ Y : LineObject (superDomain 0 0 ⊤), Nonempty Y.core.space :=
  ⟨line 0 ⊤, ⟨(⟨0, trivial⟩ : (⊤ : Opens (EuclideanSpace ℝ (Fin 0))))⟩⟩

/-- The core of an object over a point has dimension `0|1`. -/
theorem dim_core (Y : LineObject (superDomain 0 0 ⊤)) : Y.core.evenDim = 0 ∧ Y.core.oddDim = 1 :=
  ⟨Y.evenDim_core, Y.oddDim_core⟩

/-- The odd coordinate of a chart is a coordinate of the core: it does not vanish there. -/
theorem pullback_odd_ne_zero (Y : LineObject (superDomain 0 0 ⊤)) {c : LineChart Y.total}
    (hc : c ∈ Y.atlas) {y : Y.core.space} (hy : Y.incl y ∈ c.domain) :
    Y.incl.pullback c.domain c.coords.odd ≠ 0 := fun h =>
  Y.chartEval_odd_ne_zero isPoint_superDomain hc hy ((congrArg _ h).trans (map_zero _))

/-- Near its points the core of an object consists of the points at which the time is zero. -/
theorem mem_core_iff (Y : LineObject S) {c : LineChart Y.total} (hc : c ∈ Y.atlas)
    {y : Y.core.space} (hy : Y.incl y ∈ c.domain) :
    ∃ (W : Opens Y.total.space) (h : W ≤ c.domain), Y.incl y ∈ W ∧
      ∀ x : W, x.1 ∈ range Y.incl ↔ Y.total.evalAt ⟨x.1, h x.2⟩ c.coords.time = 0 :=
  Y.exists_mem_core_iff hc ⟨y, rfl⟩ hy

/-- The core of an object over a point is finite. -/
theorem finite_core (Y : LineObject (superDomain 0 0 ⊤)) : Finite Y.core.space := by
  have : Subsingleton (superDomain 0 0 ⊤).space :=
    inferInstanceAs (Subsingleton (⊤ : Opens (EuclideanSpace ℝ (Fin 0))))
  have h := Y.isProperMap_core.isCompact_preimage (isCompact_univ_iff.2 inferInstance)
  rw [preimage_univ] at h
  have : CompactSpace Y.core.space := isCompact_univ_iff.1 h
  have : DiscreteTopology Y.core.space := discreteTopology_iff_isOpen_singleton.2 fun y => by
    obtain ⟨e, hy, he⟩ := Y.isLocalHomeomorph_core y
    convert e.open_source
    exact Subset.antisymm (singleton_subset_iff.2 hy) fun z hz =>
      e.injOn hz hy (Subsingleton.elim _ _)
  exact finite_of_compact_of_discrete

/-- The parameters over which the core of an object has points form an open and closed set. -/
theorem isClopen_range (Y : LineObject S) : IsClopen (range (Y.proj.comp Y.incl)) :=
  ⟨Y.isProperMap_core.isClosedMap.isClosed_range, Y.isLocalHomeomorph_core.isOpenMap.isOpen_range⟩

/-- Near a point of the core one side consists of the points after it and the other of those before
it. -/
theorem exists_mem_side_iff (Y : LineObject S) {c : LineChart Y.total} (hc : c ∈ Y.atlas)
    {y : Y.core.space} (hy : Y.incl y ∈ c.domain) : ∃ ε : ℤˣ, ∀ᶠ x in nhds (Y.incl y),
      (x ∈ Y.plus ↔ 0 < (ε : ℤ) * c.time x) ∧ (x ∈ Y.minus ↔ (ε : ℤ) * c.time x < 0) :=
  Y.exists_unit_mem_side_iff hc ⟨y, rfl⟩ hy

/-- A core that is not empty has two sides. -/
theorem nonempty_sides (Y : LineObject S) [Nonempty Y.core.space] :
    (Y.plus : Set Y.total.space).Nonempty ∧ (Y.minus : Set Y.total.space).Nonempty :=
  have h := Y.core_subset_closure ⟨Classical.arbitrary _, rfl⟩
  ⟨closure_nonempty_iff.1 ⟨_, h.1⟩, closure_nonempty_iff.1 ⟨_, h.2⟩⟩

/-- On an open part of the line without a point of time zero there is only the empty core. -/
theorem isEmpty_core {V : Opens (EuclideanSpace ℝ (Fin (p + 1)))} (h : ∀ x ∈ V, initial x ∈ W)
    (h₀ : ∀ x ∈ V, x (Fin.last p) ≠ 0) (Y : LineObject (superDomain p q W))
    (hY : Y.toLineFamily = .ofDomain q h) : IsEmpty Y.core.space := by
  have h' := fun c hc y hy => Y.evalAt_time (c := c) (y := y) hc hy
  obtain ⟨F, core, incl, h₁, h₂, h₃, h₄, h₅, plus, minus, h₆, h₇, h₈⟩ := Y
  subst hY
  exact ⟨fun y => h₀ _ (incl y).2 ((evalAt_evenCoordinate (⟨incl y, trivial⟩ : (⊤ : Opens V))
    _).symm.trans (h' _ rfl y trivial))⟩

/-- The map of objects `φ` is the germ of `κ`. -/
def IsGermOf {f : Hom S' S} {Y' : LineObject S'} {Y : LineObject S} (φ : LineObject.Map f Y' Y)
    (κ : LocalHom Y'.total Y.total) : Prop :=
  ∃ h, φ.germ = Quot.mk _ ⟨κ, h⟩

/-- Two isometries define the same map of objects if and only if they agree near the core. -/
theorem map_eq_iff {f : Hom S' S} {Y' : LineObject S'} {Y : LineObject S}
    {φ ψ : LineObject.Map f Y' Y} {κ κ' : LocalHom Y'.total Y.total} (h : IsGermOf φ κ)
    (h' : IsGermOf ψ κ') : φ = ψ ↔ κ.AgreeNear (range Y'.incl) κ' := by
  obtain ⟨_, h⟩ := h
  obtain ⟨_, h'⟩ := h'
  exact LineObject.Map.ext_iff.trans
    ((iff_of_eq (congrArg₂ (· = ·) h h')).trans Germ.mk_eq_mk_iff)

/-- Near the core every morphism with the germ of a map of objects preserves the positive and the
negative side. -/
theorem exists_image_subset {f : Hom S' S} {Y' : LineObject S'} {Y : LineObject S}
    (φ : LineObject.Map f Y' Y) {ψ} (h : φ.germ = Quot.mk _ ψ) : ∃ U : Opens Y'.total.space,
      range Y'.incl ⊆ U ∧ ψ.1.image (U ∩ Y'.plus) ⊆ Y.plus ∧
        ψ.1.image (U ∩ Y'.minus) ⊆ Y.minus := by
  obtain ⟨χ, e, -, -, hp, hm⟩ := φ.exists_isMap
  obtain ⟨U, h₁, h₂, hU, hφ⟩ := Germ.mk_eq_mk_iff.1 (h.symm.trans e)
  have key : ∀ A : Set Y'.total.space, ψ.1.image (U ∩ A) ⊆ χ.1.image A := by
    rintro A _ ⟨x, hx, rfl⟩
    exact ⟨⟨x.1, h₂ hx.1⟩, hx.2,
      (congrArg (fun k : Hom (Y'.total.sub U) Y.total => k ⟨x.1, hx.1⟩) hφ).symm⟩
  exact ⟨U, hU, (key _).trans hp, (key _).trans hm⟩

/-- The identity and the flip of an object agree at the points of the core but are different. -/
theorem flip_ne_id (Y : LineObject S) [Nonempty Y.core.space] :
    Y.flip.germ.toFun = (LineObject.Map.id Y).germ.toFun ∧
      Y.flip.germ ≠ (LineObject.Map.id Y).germ :=
  ⟨rfl, fun h => Y.not_agreeNear_flip (range_nonempty Y.incl) (Germ.mk_eq_mk_iff.1 h)⟩

/-- An isometry of the line is a map of the point `t = 0` if and only if its time shift and its odd
translation vanish.  An odd translation fixes all points of the core but not the core itself. -/
theorem exists_map_iff :
    (∃ (φ : LineObject.Map (.id _) (line q W) (line q W)) (h : _),
      φ.germ = Quot.mk _ ⟨.ofHom (move g), h⟩) ↔ g.shift = 0 ∧ g.translation = 0 :=
  exists_map_move_iff

/-- Every map of the point `t = 0` to itself over the parameters is given by exactly one isometry of
the line that depends on the parameters. -/
theorem existsUnique_isometry (φ : LineObject.Map (.id _) (line q W) (line q W)) :
    ∃! g : LineIsometry ((superDomain p q W).functions ⊤),
      ∃ h, φ.germ = Quot.mk _ ⟨.ofHom (move g), h⟩ :=
  existsUnique_germ_eq_move φ

/-- Over a point, the point `t = 0` has two automorphisms: the isometries of the line that fix it
are the identity and the reflection of the odd coordinate. -/
theorem card_map : Nat.card (LineObject.Map (.id _) (line 0 (⊤ : Opens (EuclideanSpace ℝ (Fin 0))))
    (line 0 ⊤)) = 2 :=
  card_map_line

/-- The point `t = 0` and the same point with exchanged sides are not isomorphic. -/
theorem isEmpty_map_reverse [Nonempty W] :
    IsEmpty (LineObject.Map (.id _) (line q W) (line q W).reverse) :=
  Supermanifold.isEmpty_map_reverse

/-- An object is isomorphic to every neighbourhood of its core. -/
theorem exists_sub_object (Y : LineObject S) {U : Opens Y.total.space} (h : range Y.incl ⊆ U) :
    ∃ (Y' : LineObject S) (φ : LineObject.Map (.id S) Y' Y) (ψ : LineObject.Map (.id S) Y Y'),
      Y'.toLineFamily = Y.toLineFamily.sub U ∧ φ.germ.comp ψ.germ = .id _ ∧
        ψ.germ.comp φ.germ = .id _ :=
  ⟨Y.sub h, Y.subIncl h, Y.toSub h, rfl, Y.subIncl_comp_toSub h, Y.toSub_comp_subIncl h⟩

/-- The empty object has exactly one map to every object, over every morphism of the parameter
spaces. -/
theorem card_map_empty (f : Hom S' S) (Y : LineObject S) :
    Nat.card (LineObject.Map f (emptyObject S') Y) = 1 :=
  Nat.card_unique

/-- A map of objects need not be onto. -/
theorem exists_map_not_surjective : ∃ (Y' Y : LineObject (superDomain 0 0 ⊤))
    (φ : LineObject.Map (.id _) Y' Y), ¬ Function.Surjective φ.germ.toFun := by
  obtain ⟨Y, ⟨y⟩⟩ := exists_core_nonempty
  refine ⟨emptyObject _, Y, default, fun h => ?_⟩
  obtain ⟨⟨_, x, -⟩, -⟩ := h ⟨_, y, rfl⟩
  exact isEmptyElim x

/-- The point `t = 0` is pulled back along every morphism `f` of superdomains: there is a map over
`f` to it from the point `t = 0`, and each map over a composite `f ∘ k` factors through this one in
exactly one way. -/
theorem exists_cartesian_map (f : Hom (superDomain p' q' W') (superDomain p q W)) :
    ∃ φ : LineObject.Map f (line q' W') (line q W), ∀ (S : Supermanifold.{0})
      (k : Hom S (superDomain p' q' W')) (Y : LineObject S)
      (χ : LineObject.Map (f.comp k) Y (line q W)), ∃! ψ : LineObject.Map k Y (line q' W'),
        φ.comp ψ = χ :=
  ⟨FurtherNotions.PulledLine.map f, fun _ _ _ => FurtherNotions.PulledLine.existsUnique_map_comp⟩

end Object

section Bordism

/-- The core of a bordism over a point is compact. -/
theorem isCompact_core {Y₀ Y₁ : LineObject (superDomain 0 0 ⊤)} (B : LineBordism Y₀ Y₁) :
    IsCompact B.core := by
  have : Subsingleton (superDomain 0 0 ⊤).space :=
    inferInstanceAs (Subsingleton (⊤ : Opens (EuclideanSpace ℝ (Fin 0))))
  have h := B.isProperMap_core.isCompact_preimage (isCompact_univ_iff.2 inferInstance)
  rw [preimage_univ] at h
  exact isCompact_iff_compactSpace.2 (isCompact_univ_iff.1 h)

/-- The boundary of the core of a bordism consists of the images of the cores of its ends. -/
theorem frontier_core {Y₀ Y₁ : LineObject S} (B : LineBordism Y₀ Y₁) :
    frontier B.core = B.source.image (range Y₀.incl) ∪ B.target.image (range Y₁.incl) :=
  B.frontier_core

/-- A connected family that is not compact, as the line, contains no core of a bordism from the
empty object to itself, except the empty one. -/
theorem core_eq_empty (B : LineBordism (emptyObject (superDomain 0 0 ⊤)) (emptyObject _))
    [PreconnectedSpace B.family.total.space] [NoncompactSpace B.family.total.space] :
    B.core = ∅ := by
  have h : IsClopen B.core := isClopen_iff_frontier_eq_empty.2 (by
    rw [B.frontier_core, range_eq_empty]
    simp [LocalHom.image])
  exact (isClopen_iff.1 h).resolve_right fun h => noncompact_univ _ (h ▸ isCompact_core B)

/-- The isometry `g` at the one end and the identity at the other make the line a bordism from the
point `t = 0` to itself if and only if the time shift of `g` is nowhere negative. -/
theorem exists_interval_iff :
    (∃ B : LineBordism (line q W) (line q W), (⟨B.family, B.source, B.target⟩ :
      Σ F : LineFamily (superDomain p q W),
        LocalHom (line q W).total F.total × LocalHom (line q W).total F.total) =
          ⟨(line q W).toLineFamily, .ofHom (move g), .ofHom (.id _)⟩) ↔
            ∀ s, 0 ≤ domainValue g.shift s := by
  refine ⟨fun ⟨B, hB⟩ s => ?_, fun h => ⟨interval h, rfl⟩⟩
  obtain ⟨F, i, j, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ := B
  cases hB
  by_contra hn
  obtain ⟨x, hx, rfl⟩ := exists_zero (q := q) s
  refine disjoint_left.1 h₇ ((mem_image_move g fun h => 0 < h).2 ?_)
    (mem_image_id.2 (.inr hx))
  rw [range_incl_line.subset hx, zero_sub]
  exact neg_pos.2 (not_le.1 hn)

/-- A map of bordisms is determined by the map of the families. -/
theorem map_ext {f : Hom S' S} {Y₀' Y₁' : LineObject S'} {Y₀ Y₁ : LineObject S}
    {B' : LineBordism Y₀' Y₁'} {B : LineBordism Y₀ Y₁} {φ ψ : LineBordism.Map f B' B}
    (h : φ.onFamily = ψ.onFamily) : φ = ψ :=
  LineBordism.Map.ext_onFamily h

/-- An interval is isomorphic, with the identity at the outgoing end, to the identity bordism if and
only if the time shift and the odd translation of its isometry vanish. -/
theorem exists_map_refl_iff (h : ∀ s, 0 ≤ domainValue g.shift s) :
    (∃ φ : LineBordism.Map (.id _) (interval h) (line q W).refl, φ.onTarget = .id _) ↔
      g.shift = 0 ∧ g.translation = 0 :=
  Supermanifold.exists_map_refl_iff h

/-- Intervals are isomorphic, with the identity at both ends, if and only if they are given by the
same isometry. -/
theorem exists_map_interval_iff (h : ∀ s, 0 ≤ domainValue g.shift s)
    (h' : ∀ s, 0 ≤ domainValue g'.shift s) :
    (∃ φ : LineBordism.Map (.id _) (interval h) (interval h'),
      φ.onSource = .id _ ∧ φ.onTarget = .id _) ↔ g = g' :=
  ⟨fun ⟨φ, e, e'⟩ => eq_of_intervalMap φ e e', fun e => by subst e; exact ⟨.id _, rfl, rfl⟩⟩

/-- A bordism is isomorphic to every neighbourhood of its core. -/
theorem exists_sub_bordism {Y₀ Y₁ : LineObject S} (B : LineBordism Y₀ Y₁)
    {X : Opens B.family.total.space} (h : B.core ⊆ X) :
    ∃ (B' : LineBordism Y₀ Y₁) (φ : LineBordism.Map (.id S) B' B)
      (ψ : LineBordism.Map (.id S) B B'), B'.family = B.family.sub X ∧
        φ.onFamily.comp ψ.onFamily = .id _ ∧ ψ.onFamily.comp φ.onFamily = .id _ :=
  ⟨B.sub h, B.subIncl h, B.toSub h, rfl, B.subIncl_comp_toSub h, B.toSub_comp_subIncl h⟩

/-- A bordism that is glued from two identities has equal incoming and outgoing maps. -/
theorem incoming_eq_outgoing {Y : LineObject S} {B : LineBordism Y Y}
    {g₁ g₂ : Germ Y.refl.core B.core}
    (h : LineBordism.IsGluing (B₁ := Y.refl) (B₂ := Y.refl) g₁ g₂) : B.incoming = B.outgoing :=
  h.2.1.1.symm.trans (h.2.1.2.2.trans h.2.1.2.1)

/-- Any two bordisms with a common object can be glued. -/
theorem exists_isGluing {Y₀ Y₁ Y₂ : LineObject S} (B₁ : LineBordism Y₀ Y₁)
    (B₂ : LineBordism Y₁ Y₂) : ∃ (B : LineBordism Y₀ Y₂) (a₁ : Germ B₁.core B.core)
      (a₂ : Germ B₂.core B.core), LineBordism.IsGluing a₁ a₂ :=
  LineBordism.exists_gluing B₁ B₂

/-- Bordisms that are glued from the same bordisms are isomorphic, by exactly one map that is the
identity of the ends and compatible with the maps of the parts. -/
theorem existsUnique_map {Y₀ Y₁ Y₂ : LineObject S} {B₁ : LineBordism Y₀ Y₁} {B₂ : LineBordism Y₁ Y₂}
    {B B' : LineBordism Y₀ Y₂} {a₁ : Germ B₁.core B.core} {a₂ : Germ B₂.core B.core}
    {b₁ : Germ B₁.core B'.core} {b₂ : Germ B₂.core B'.core} (h : LineBordism.IsGluing a₁ a₂)
    (h' : LineBordism.IsGluing b₁ b₂) : ∃! φ : LineBordism.Map (.id S) B B',
      φ.onSource = .id Y₀ ∧ φ.onTarget = .id Y₂ ∧ φ.onFamily.comp a₁ = b₁ ∧
        φ.onFamily.comp a₂ = b₂ :=
  h.existsUnique_map h'

/-- The cores of two bordisms meet, after gluing, only in the core of the object in the middle. -/
theorem apply_eq_iff {Y₀ Y₁ Y₂ : LineObject S} {B₁ : LineBordism Y₀ Y₁} {B₂ : LineBordism Y₁ Y₂}
    {B : LineBordism Y₀ Y₂} {g₁ : Germ B₁.core B.core} {g₂ : Germ B₂.core B.core}
    (h : LineBordism.IsGluing g₁ g₂) {x y} : g₁.toFun x = g₂.toFun y ↔
      ∃ z, B₁.outgoing.toFun z = x ∧ B₂.incoming.toFun z = y := by
  obtain ⟨-, ⟨-, -, h⟩, hb, -⟩ := h
  have h (z) : g₁.toFun (B₁.outgoing.toFun z) = g₂.toFun (B₂.incoming.toFun z) := by
    rw [← Germ.toFun_comp, ← Germ.toFun_comp, h]
  refine ⟨fun e => ?_, by rintro ⟨z, rfl, rfl⟩; exact h z⟩
  by_cases hx : x ∈ range B₁.outgoing.toFun
  · obtain ⟨z, rfl⟩ := hx
    exact ⟨z, rfl, Sum.inr_injective (hb (a₁ := .inr _) (a₂ := .inr y) ((h z).symm.trans e))⟩
  · exact (Sum.inl_ne_inr (hb (a₁ := .inl ⟨x, hx⟩) (a₂ := .inr y) e)).elim

/-- The ends of the incoming object may meet: there is an elbow of length zero, a bordism from two
points to the empty object whose core is a single point. -/
theorem exists_elbow : ∃ (Y₀ Y₁ : LineObject (superDomain 0 0 ⊤)) (B : LineBordism Y₀ Y₁)
    (x : B.family.total.space), IsEmpty Y₁.core.space ∧ B.core = {x} ∧
      ¬ Function.Injective B.incoming.toFun := by
  let z := LineFamily.GlobalCoords.zeroTime 0 (⊤ : Opens (EuclideanSpace ℝ (Fin 0)))
  let k : z.core.space := (⟨0, trivial⟩ : (⊤ : Opens (EuclideanSpace ℝ (Fin 0))))
  refine ⟨_, _, z.elbow one_pos, z.onCircle (half_pos one_pos) 1 0 k, inferInstance, ?_,
    fun h => ?_⟩
  · rw [z.core_elbow, ← z.range_onCircle]
    have : Subsingleton z.core.space :=
      inferInstanceAs (Subsingleton (⊤ : Opens (EuclideanSpace ℝ (Fin 0))))
    exact subset_antisymm (range_subset_iff.2 fun x => congrArg _ (Subsingleton.elim x k))
      (singleton_subset_iff.2 ⟨k, rfl⟩)
  · exact Sum.inl_ne_inr ((z.isEmbedding_ends one_pos 1).1.injective
      (congrArg Subtype.val (h (z.elbow_incoming_eq one_pos k))))

/-- The ends of the outgoing object never meet. -/
theorem injective_outgoing {Y₀ Y₁ : LineObject S} (B : LineBordism Y₀ Y₁) :
    Function.Injective B.outgoing.toFun :=
  B.injective_outgoing

/-- Intervals are glued by multiplying the isometries. -/
theorem exists_isGluing_iff (h₁ : ∀ s, 0 ≤ domainValue g₁.shift s)
    (h₂ : ∀ s, 0 ≤ domainValue g₂.shift s) (h : ∀ s, 0 ≤ domainValue g.shift s) :
    (∃ (a₁ : Germ (interval h₁).core (interval h).core)
      (a₂ : Germ (interval h₂).core (interval h).core), LineBordism.IsGluing a₁ a₂) ↔
        g = g₂ * g₁ :=
  ⟨fun ⟨_, _, ha⟩ => eq_mul_of_isGluing ha, fun e => by
    subst e; exact ⟨_, _, isGluing_interval h₁ h₂ h⟩⟩

/-- A bordism is the disjoint union of itself and itself only if its core is empty. -/
theorem isUnion_id_id_iff {Y₀ Y₁ : LineObject S} (B : LineBordism Y₀ Y₁) :
    (LineBordism.Map.id B).IsUnion (.id B) ↔ B.core = ∅ := by
  refine ⟨fun h => eq_empty_of_forall_notMem fun x hx => ?_, fun h => ?_⟩
  · exact Sum.inl_ne_inr (h.2.2.1 (a₁ := .inl ⟨x, hx⟩) (a₂ := .inr ⟨x, hx⟩) rfl)
  · have : IsEmpty B.core := isEmpty_coe_sort.2 h
    have := B.isEmpty_source
    have := B.isEmpty_target
    have key {α : Type} [IsEmpty α] (f : α ⊕ α → α) : Function.Bijective f :=
      ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩
    exact ⟨key _, key _, key _⟩

/-- The empty bordism has exactly one map to every bordism, over every morphism of the parameter
spaces. -/
theorem card_map_emptyBordism (f : Hom S' S) {Y₀ Y₁ : LineObject S} (B : LineBordism Y₀ Y₁) :
    Nat.card (LineBordism.Map f (emptyBordism S') B) = 1 :=
  Nat.card_unique

/-- A map of bordisms need not be onto. -/
theorem exists_bordismMap_not_surjective : ∃ (Y₀' Y₁' Y₀ Y₁ : LineObject (superDomain 0 0 ⊤))
    (B' : LineBordism Y₀' Y₁') (B : LineBordism Y₀ Y₁) (φ : LineBordism.Map (.id _) B' B),
      ¬ Function.Surjective φ.onFamily.toFun := by
  obtain ⟨Y, ⟨y⟩⟩ := exists_core_nonempty
  refine ⟨_, _, _, _, emptyBordism _, Y.refl, default, fun h => ?_⟩
  obtain ⟨x, -⟩ := h ⟨Y.incl y, (LineBordism.core_refl Y).superset ⟨y, rfl⟩⟩
  exact isEmptyElim x

/-- Intervals are pulled back along every morphism `f` of superdomains, together with the isometries
that define them: there is a map over `f` to an interval from an interval, and each map over a
composite `f ∘ k` factors through this one in exactly one way. -/
theorem exists_cartesian_interval (f : Hom (superDomain p' q' W') (superDomain p q W))
    (h : ∀ s, 0 ≤ domainValue g.shift s) :
    ∃ (h' : ∀ s, 0 ≤ domainValue (g.map f.onGlobal).shift s)
      (φ : LineBordism.Map f (interval h') (interval h)), ∀ (S : Supermanifold.{0})
      (k : Hom S (superDomain p' q' W')) (Y₀ Y₁ : LineObject S) (B : LineBordism Y₀ Y₁)
      (χ : LineBordism.Map (f.comp k) B (interval h)), ∃! ψ : LineBordism.Map k B (interval h'),
        φ.comp ψ = χ :=
  ⟨fun s => (h (f s)).trans_eq (evalAt_onGlobal f g.shift s).symm,
    FurtherNotions.PulledLine.intervalMap h _,
    fun _ _ _ _ _ => FurtherNotions.PulledLine.existsUnique_intervalMap_comp⟩

end Bordism

end Supermanifold.LineBordismTests
