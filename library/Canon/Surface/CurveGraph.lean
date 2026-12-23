/-
The curve graph of a surface and its symmetries induced by homeomorphisms.
-/
import Canon.Surface.Multicurve
import Canon.Surface.Peripheral
import Canon.Lemmas.Surface.Curve
import Canon.Lemmas.Surface.PeripheralLoop
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Algebra.Order.Group.End

/-!
# The curve graph

The curve graph of a surface has the free isotopy classes of essential simple closed curves as
vertices and joins two distinct classes when they have disjoint members.  It is the 1-skeleton
of the curve complex, whose simplices are the finite sets of classes with pairwise disjoint
members.  The surfaces intended are those of genus `g` with `n` punctures and without boundary,
`3 g - 3 + n ≥ 2`, but the definitions make sense for any topological space.

## Main definitions

* `Surface.IsEssentialCurve C`: a simple closed curve that bounds neither a disc nor a
  once-punctured disc.
* `Surface.EssentialCurveClass S`: the free isotopy classes of these curves.
* `Surface.curveGraph S`: the curve graph.
* `Surface.curveGraphMap S`: the action of the homeomorphisms of `S` on the curve graph.
-/

namespace Surface

/-- A subset `C` of a surface without boundary is an *essential* simple closed curve when it is
a simple closed curve that bounds neither an embedded disc nor an embedded once-punctured disc,
so is neither trivial nor parallel to a puncture: it is non-trivial and non-peripheral.

See more: masur-minsky-geometry-complex-curves p.6
Convention: the surfaces are closed surfaces less finitely many punctures, which are not points of the space, so a once-punctured disc is closed in the surface; a compact surface with boundary is replaced by its interior. -/
def IsEssentialCurve {S : Type*} [TopologicalSpace S] (C : Set S) : Prop :=
  IsSimpleClosedCurve C ∧ ¬ BoundsDisk C ∧ ¬ IsPeripheralLoop C

variable (S : Type*) [TopologicalSpace S]

/-- The free isotopy classes of essential simple closed curves of `S`, the vertices of the curve
complex of `S`: those classes of multicurves (`Surface.MulticurveClass`, isotopy through
embeddings) that contain an essential simple closed curve.  Classes under ambient isotopy with
compact support are `Surface.CurveClass`; a homeomorphism isotopic to the identity need not have
compact support, whence the freer relation here.

See more: masur-minsky-geometry-complex-curves p.6
Convention: the surfaces are closed surfaces less finitely many punctures; curves are unoriented subsets, and an isotopy is a homotopy through embeddings; on a surface these classes are the homotopy classes of such curves. -/
def EssentialCurveClass : Type _ :=
  {c : MulticurveClass S // ∃ C : Set S, C ∈ c ∧ IsEssentialCurve C}

variable {S}

/-- An essential curve is a multicurve. -/
theorem IsEssentialCurve.isMulticurve {C : Set S} (hC : IsEssentialCurve C) : IsMulticurve C :=
  hC.1.isMulticurve hC.2.1

/-- The class of an essential curve. -/
def EssentialCurveClass.mk (C : Set S) (hC : IsEssentialCurve C) : EssentialCurveClass S :=
  ⟨MulticurveClass.mk C hC.isMulticurve, C, ⟨hC.isMulticurve, rfl⟩, hC⟩

/-- The subset `C` represents the class `a`: it is an essential curve with this class. -/
instance : Membership (Set S) (EssentialCurveClass S) where
  mem a C := ∃ hC : IsEssentialCurve C, EssentialCurveClass.mk C hC = a

theorem EssentialCurveClass.exists_mk (a : EssentialCurveClass S) :
    ∃ (C : Set S) (hC : IsEssentialCurve C), EssentialCurveClass.mk C hC = a := by
  obtain ⟨c, C, ⟨h, rfl⟩, hC⟩ := a
  exact ⟨C, hC, rfl⟩

variable (S)

/-- The *curve graph* of `S`: the vertices are the free isotopy classes of essential simple
closed curves, and two distinct classes are adjacent exactly when they have disjoint
representatives.  Its path metric is `SimpleGraph.dist`.

See more: masur-minsky-geometry-complex-curves p.6
Convention: the surfaces are closed surfaces less finitely many punctures; the 1-skeleton of the curve complex, with adjacency by disjointness also on the surfaces with 3g − 3 + n ≤ 1, where some sources use other rules. -/
def curveGraph : SimpleGraph (EssentialCurveClass S) where
  Adj a b := a ≠ b ∧ ∃ C D : Set S, C ∈ a ∧ D ∈ b ∧ Disjoint C D
  symm := ⟨fun _ _ ⟨hne, C, D, hC, hD, h⟩ => ⟨hne.symm, D, C, hD, hC, h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {S}

/-- A homeomorphism carries essential curves to essential curves. -/
theorem IsEssentialCurve.image {T : Type*} [TopologicalSpace T] {C : Set S}
    (hC : IsEssentialCurve C) (e : S ≃ₜ T) : IsEssentialCurve (e '' C) :=
  ⟨(isSimpleClosedCurve_image_homeomorph e C).2 hC.1,
    fun h => hC.2.1 ((boundsDisk_image_homeomorph e C).1 h),
    fun h => hC.2.2 (by simpa [Set.image_image] using h.image_homeomorph e.symm)⟩

/-- The class of the image of a representative. -/
def EssentialCurveClass.map (e : S ≃ₜ S) (a : EssentialCurveClass S) : EssentialCurveClass S :=
  ⟨Quot.map (fun C => ⟨e '' C.1, C.2.image_homeomorph e⟩) (fun _ _ h => h.image e) a.1, by
    obtain ⟨C, ⟨h, hc⟩, hC⟩ := a.2
    exact ⟨e '' C, ⟨h.image_homeomorph e, by rw [← hc]; rfl⟩, hC.image e⟩⟩

theorem EssentialCurveClass.map_mk (e : S ≃ₜ S) {C : Set S} (hC : IsEssentialCurve C) :
    EssentialCurveClass.map e (EssentialCurveClass.mk C hC) =
      EssentialCurveClass.mk (e '' C) (hC.image e) :=
  rfl

theorem EssentialCurveClass.mem_map {e : S ≃ₜ S} {a : EssentialCurveClass S} {C : Set S}
    (h : C ∈ a) : e '' C ∈ EssentialCurveClass.map e a := by
  obtain ⟨hC, rfl⟩ := h
  exact ⟨hC.image e, rfl⟩

theorem EssentialCurveClass.map_one (a : EssentialCurveClass S) :
    EssentialCurveClass.map (1 : S ≃ₜ S) a = a := by
  obtain ⟨C, hC, rfl⟩ := a.exists_mk
  exact Subtype.ext (congrArg (Quot.mk _) (Subtype.ext (Set.image_id C)))

theorem EssentialCurveClass.map_mul (e f : S ≃ₜ S) (a : EssentialCurveClass S) :
    EssentialCurveClass.map (e * f) a = EssentialCurveClass.map e (EssentialCurveClass.map f a) := by
  obtain ⟨C, hC, rfl⟩ := a.exists_mk
  exact Subtype.ext (congrArg (Quot.mk _) (Subtype.ext (Set.image_comp e f C)))

/-- The permutation of the classes induced by a homeomorphism. -/
def EssentialCurveClass.perm (e : S ≃ₜ S) : Equiv.Perm (EssentialCurveClass S) where
  toFun := EssentialCurveClass.map e
  invFun := EssentialCurveClass.map e⁻¹
  left_inv a := by rw [← EssentialCurveClass.map_mul, inv_mul_cancel, EssentialCurveClass.map_one]
  right_inv a := by rw [← EssentialCurveClass.map_mul, mul_inv_cancel, EssentialCurveClass.map_one]

theorem adj_map (e : S ≃ₜ S) {a b : EssentialCurveClass S} (h : (curveGraph S).Adj a b) :
    (curveGraph S).Adj (EssentialCurveClass.map e a) (EssentialCurveClass.map e b) := by
  obtain ⟨hne, C, D, hC, hD, hd⟩ := h
  exact ⟨fun he => hne ((EssentialCurveClass.perm e).injective he), e '' C, e '' D,
    EssentialCurveClass.mem_map hC, EssentialCurveClass.mem_map hD,
    hd.image e.injective.injOn (Set.subset_univ _) (Set.subset_univ _)⟩

variable (S)

/-- The homeomorphisms of `S` act on its curve graph by graph automorphisms, hence by isometries
of the path metric: a homeomorphism sends the class of `C` to the class of its image.

See more: standard textbooks -/
def curveGraphMap : (S ≃ₜ S) →* (curveGraph S ≃g curveGraph S) where
  toFun e :=
    { toEquiv := EssentialCurveClass.perm e
      map_rel_iff' := fun {a b} => ⟨fun h => by
        simpa [EssentialCurveClass.perm, ← EssentialCurveClass.map_mul,
          EssentialCurveClass.map_one] using adj_map e⁻¹ h, adj_map e⟩ }
  map_one' := RelIso.ext fun a => EssentialCurveClass.map_one a
  map_mul' e f := RelIso.ext fun a => EssentialCurveClass.map_mul e f a

end Surface
