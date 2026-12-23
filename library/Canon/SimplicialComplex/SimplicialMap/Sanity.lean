/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.SimplicialComplex.SimplicialMap
import Canon.Lemmas.SimplicialComplex.Examples
import Canon.Topology.PiecewiseLinear.SimplicialManifold
import Mathlib.Order.Fin.Basic

/-!
# Tests for combinatorial maps and simplicial maps

* Combinatorial maps.  `f` is a combinatorial map from `K` to `L` exactly when Mathlib's image
  complex `K.map f` is a subcomplex of `L`; the identity is one exactly when `K` is a subcomplex
  of `L`; they compose, send vertices to vertices, and depend only on the values at the vertices.
  A constant map onto a vertex is combinatorial, and so is the map that collapses the
  tetrahedron onto a triangle; the identity from the full triangle to its boundary is not.  A
  bijection of the vertices is combinatorial in both directions exactly when it carries `K`
  onto `L`.
* Orders of the simplices.  A total order of all vertices orders every simplex.  A family of
  total orders of the simplices that is compatible with passing to faces is the same as one
  relation that orders the simplices.  The cyclic relation `0 < 1 < 2 < 0` orders the boundary
  of the triangle, comes from no total order of the vertices, and does not order the full
  triangle.
* Simplicial maps.  The identity is simplicial exactly for ordered complexes; simplicial maps
  compose; for total orders of the vertices they are the combinatorial maps that are monotone
  on every simplex, and between full simplices they are the monotone maps: the face maps and
  the degeneracy maps of the standard ordered tetrahedron `(0123)` are simplicial.  The
  exchange of the vertices `0` and `1` of the tetrahedron is combinatorial and not simplicial.
  The rotation of the boundary of the triangle is simplicial for the cyclic orders and not for
  the standard ones.  The order is compared inside the simplices only, so the exchange of two
  isolated points is simplicial, and on a simplex that is not collapsed a simplicial map is
  strictly increasing.
* The earlier notions.  `IsCombinatorial` and `IsSimplicial` agree with the combinatorial maps
  and the simplicial maps of `Canon.Topology.PiecewiseLinear.SimplicialManifold`.
-/

namespace PreAbstractSimplicialComplex

namespace SimplicialMapSanity

variable {U V W : Type*}

/-! ### Combinatorial maps -/

section Combinatorial

variable [DecidableEq V] [DecidableEq W] {K : PreAbstractSimplicialComplex U}
  {L : PreAbstractSimplicialComplex V} {M : PreAbstractSimplicialComplex W}

/-- **The link with Mathlib's image complex.**  A map of the vertices is a combinatorial map
from `K` to `L` exactly when the image complex `K.map f`, whose simplices are the images of the
simplices of `K`, is a subcomplex of `L`. -/
theorem isCombinatorial_iff_map_le {f : U → V} : K.IsCombinatorial L f ↔ K.map f ≤ L :=
  ⟨fun h _ ⟨σ, hσ, e⟩ => e ▸ h σ hσ, fun h σ hσ => h ⟨σ, hσ, rfl⟩⟩

/-- The identity of the vertices is a combinatorial map from `K` to `L` exactly when `K` is a
subcomplex of `L`; in particular the identity of a complex is combinatorial. -/
theorem isCombinatorial_id_iff {K L : PreAbstractSimplicialComplex V} :
    K.IsCombinatorial L id ↔ K ≤ L :=
  ⟨fun h σ hσ => by simpa using h σ hσ, fun h σ hσ => by simpa using h hσ⟩

/-- Combinatorial maps compose. -/
theorem IsCombinatorial.comp {f : U → V} {g : V → W} (hf : K.IsCombinatorial L f)
    (hg : L.IsCombinatorial M g) : K.IsCombinatorial M (g ∘ f) := fun σ hσ => by
  rw [← Finset.image_image]
  exact hg _ (hf σ hσ)

/-- A combinatorial map sends vertices to vertices. -/
theorem IsCombinatorial.singleton_mem {f : U → V} (hf : K.IsCombinatorial L f) {v : U}
    (hv : {v} ∈ K.faces) : {f v} ∈ L.faces := by
  simpa using hf _ hv

/-- Only the values at the vertices matter: two maps that agree on every vertex of `K` are
combinatorial maps from `K` to `L` together. -/
theorem isCombinatorial_congr {f g : U → V} (h : ∀ v, {v} ∈ K.faces → f v = g v) :
    K.IsCombinatorial L f ↔ K.IsCombinatorial L g := by
  have key : ∀ σ ∈ K.faces, σ.image f = σ.image g := fun σ hσ =>
    Finset.image_congr fun v hv =>
      h v ((K.isRelLowerSet_faces hσ).2 (Finset.singleton_subset_iff.2 hv)
        (Finset.singleton_nonempty v))
  exact ⟨fun hf σ hσ => key σ hσ ▸ hf σ hσ, fun hg σ hσ => (key σ hσ).symm ▸ hg σ hσ⟩

/-- **Collapsing.**  A constant map onto a vertex of `L` is a combinatorial map from every
complex: every simplex is collapsed onto that vertex. -/
theorem isCombinatorial_const {a : V} (ha : {a} ∈ L.faces) :
    K.IsCombinatorial L fun _ => a := fun σ hσ => by
  rw [Finset.image_const (K.isRelLowerSet_faces hσ).1]
  exact ha

/-- Every map is a combinatorial map into the full simplex. -/
theorem isCombinatorial_top (f : U → V) : K.IsCombinatorial ⊤ f := fun _ hσ =>
  Finset.image_nonempty.2 (K.isRelLowerSet_faces hσ).1

/-- **A bijection of the vertices** is combinatorial in both directions exactly when it carries
the simplices of `K` onto the simplices of `L`: the combinatorial isomorphisms are the
renamings of the vertices. -/
theorem isCombinatorial_equiv_iff [DecidableEq U] (e : U ≃ V) :
    K.IsCombinatorial L e ∧ L.IsCombinatorial K e.symm ↔ K.map e = L := by
  constructor
  · rintro ⟨h, h'⟩
    refine le_antisymm (isCombinatorial_iff_map_le.1 h) fun τ hτ => ⟨τ.image e.symm, h' τ hτ, ?_⟩
    change (τ.image e.symm).image e = τ
    rw [Finset.image_image]
    simp
  · rintro rfl
    refine ⟨fun σ hσ => ⟨σ, hσ, rfl⟩, ?_⟩
    rintro _ ⟨σ, hσ, rfl⟩
    rw [Finset.image_image]
    simpa using hσ

/-- The map that sends the vertices `0, 1, 2, 3` of the tetrahedron to the vertices
`0, 0, 1, 2` of the triangle is combinatorial, and it collapses the tetrahedron onto a simplex
with fewer vertices. -/
theorem isCombinatorial_predAbove_tetrahedron :
    (skeleton (Fin 4) 3).IsCombinatorial (skeleton (Fin 3) 2) (Fin.predAbove 0) ∧
      ((Finset.univ : Finset (Fin 4)).image (Fin.predAbove 0)).card = 3 :=
  ⟨fun _ hσ => ⟨Finset.image_nonempty.2 hσ.1, (Finset.card_le_univ _).trans (by simp)⟩,
    by decide⟩

/-- Something that fails: the identity of the three vertices is not a combinatorial map from the
full triangle to its boundary, the image of the triangle itself being no simplex of the
boundary. -/
theorem not_isCombinatorial_id_triangle_boundary :
    ¬ (skeleton (Fin 3) 2).IsCombinatorial (skeleton (Fin 3) 1) id := fun h => by
  have h1 := h Finset.univ ⟨Finset.univ_nonempty, by simp⟩
  rw [Finset.image_id] at h1
  exact absurd h1.2 (by simp)

end Combinatorial

/-! ### Orders of the simplices -/

section VertexOrder

variable {K L : PreAbstractSimplicialComplex V} {r : V → V → Prop}

/-- **The link with Mathlib's strict total orders.**  A relation orders the simplices of `K`
exactly when its restriction to the vertices of each simplex is a strict total order in
Mathlib's sense. -/
theorem isVertexOrder_iff_isStrictTotalOrder :
    K.IsVertexOrder r ↔ ∀ σ ∈ K.faces, IsStrictTotalOrder σ fun v w : σ => r v w := by
  constructor
  · intro h σ hσ
    obtain ⟨h1, h2, h3⟩ := h σ hσ
    exact
      { trichotomous := fun a b hab hba => by
          by_contra hne
          rcases h3 a a.2 b b.2 (fun e => hne (Subtype.ext e)) with h | h
          exacts [hab h, hba h]
        irrefl := fun a => h1 a a.2
        trans := fun a b c => h2 a a.2 b b.2 c c.2 }
  · intro h σ hσ
    have hσ' := h σ hσ
    refine ⟨fun v hv => hσ'.irrefl ⟨v, hv⟩,
      fun u hu v hv w hw => hσ'.trans ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩, fun v hv w hw hne => ?_⟩
    by_contra hcon
    rw [not_or] at hcon
    exact hne (congrArg Subtype.val (hσ'.trichotomous ⟨v, hv⟩ ⟨w, hw⟩ hcon.1 hcon.2))

/-- **Orders chosen simplex by simplex.**  Let every simplex `σ` of `K` carry a strict total
order `o σ` of its vertices, the order of a face being the restriction of the order of the
simplex.  Then two vertices of a common simplex are compared in the same way in all simplices
that contain both, and the resulting relation orders the simplices of `K` and restricts to
`o σ` on every simplex `σ`.  Conversely a relation `r` that orders the simplices gives the
compatible family `o σ = r`, by `isVertexOrder_iff_isStrictTotalOrder`. -/
theorem isVertexOrder_of_compatible (o : Finset V → V → V → Prop)
    (ho : ∀ σ ∈ K.faces, IsStrictTotalOrder σ fun v w : σ => o σ v w)
    (hc : ∀ σ ∈ K.faces, ∀ τ ∈ K.faces, τ ⊆ σ → ∀ v ∈ τ, ∀ w ∈ τ, o τ v w ↔ o σ v w) :
    (K.IsVertexOrder fun v w => ∃ τ ∈ K.faces, v ∈ τ ∧ w ∈ τ ∧ o τ v w) ∧
      ∀ σ ∈ K.faces, ∀ v ∈ σ, ∀ w ∈ σ,
        (∃ τ ∈ K.faces, v ∈ τ ∧ w ∈ τ ∧ o τ v w) ↔ o σ v w := by
  classical
  have key : ∀ σ ∈ K.faces, ∀ v ∈ σ, ∀ w ∈ σ,
      (∃ τ ∈ K.faces, v ∈ τ ∧ w ∈ τ ∧ o τ v w) ↔ o σ v w := by
    intro σ hσ v hv w hw
    refine ⟨?_, fun h => ⟨σ, hσ, hv, hw, h⟩⟩
    rintro ⟨τ, hτ, hvτ, hwτ, h⟩
    have hρτ : ({v, w} : Finset V) ⊆ τ := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hvτ
      · rwa [Finset.mem_singleton.1 hx]
    have hρσ : ({v, w} : Finset V) ⊆ σ := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hv
      · rwa [Finset.mem_singleton.1 hx]
    have hρ : ({v, w} : Finset V) ∈ K.faces :=
      (K.isRelLowerSet_faces hτ).2 hρτ (Finset.insert_nonempty _ _)
    have hvρ : v ∈ ({v, w} : Finset V) := Finset.mem_insert_self _ _
    have hwρ : w ∈ ({v, w} : Finset V) := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    exact (hc σ hσ _ hρ hρσ v hvρ w hwρ).1 ((hc τ hτ _ hρ hρτ v hvρ w hwρ).2 h)
  refine ⟨isVertexOrder_iff_isStrictTotalOrder.2 fun σ hσ => ?_, key⟩
  have e : (fun v w : σ => ∃ τ ∈ K.faces, (v : V) ∈ τ ∧ (w : V) ∈ τ ∧ o τ v w) =
      fun v w : σ => o σ v w :=
    funext fun v => funext fun w => propext (key σ hσ v v.2 w w.2)
  rw [e]
  exact ho σ hσ

/-- A total order of all the vertices orders every simplex: a complex whose vertices are
totally ordered is a simplicial complex. -/
theorem isVertexOrder_lt [LinearOrder V] (K : PreAbstractSimplicialComplex V) :
    K.IsVertexOrder (· < ·) := fun _ _ =>
  ⟨fun v _ => lt_irrefl v, fun _ _ _ _ _ _ => lt_trans, fun _ _ _ _ => lt_or_gt_of_ne⟩

/-- **The standard ordered tetrahedron** `(0123)` on the vertices `0 < 1 < 2 < 3`, the example
of the source, is a simplicial complex. -/
theorem isVertexOrder_tetrahedron : (skeleton (Fin 4) 3).IsVertexOrder (· < ·) :=
  isVertexOrder_lt _

/-- A subcomplex of a simplicial complex is a simplicial complex, with the same orders. -/
theorem IsVertexOrder.mono (h : K ≤ L) (hL : L.IsVertexOrder r) : K.IsVertexOrder r :=
  fun σ hσ => hL σ (h hσ)

/-- In a simplicial complex two distinct vertices of a simplex are compared in exactly one
way. -/
theorem IsVertexOrder.not_lt_of_lt (hK : K.IsVertexOrder r) {σ : Finset V} (hσ : σ ∈ K.faces)
    {v w : V} (hv : v ∈ σ) (hw : w ∈ σ) (h : r v w) : ¬ r w v := fun h' =>
  (hK σ hσ).1 v hv ((hK σ hσ).2.1 v hv w hw v hv h h')

/-- The cyclic relation `0 < 1 < 2 < 0` on three vertices, `v < w` when `w = v + 1`, orders
the boundary of the triangle, whose simplices are the three vertices and the three edges: the
orders of the simplices of a simplicial complex need not come from one total order of all the
vertices. -/
theorem isVertexOrder_cyclic_boundary :
    (skeleton (Fin 3) 1).IsVertexOrder fun v w => w = v + 1 := by
  intro σ hσ
  have h1 : ∀ v : Fin 3, ¬ v = v + 1 := by decide
  have h2 : ∀ u v w : Fin 3, v = u + 1 → w = v + 1 →
      ({u, v, w} : Finset (Fin 3)).card = 3 := by decide
  have h3 : ∀ v w : Fin 3, v ≠ w → w = v + 1 ∨ v = w + 1 := by decide
  refine ⟨fun v _ => h1 v, fun u hu v hv w hw huv hvw => ?_, fun v _ w _ => h3 v w⟩
  have hsub : ({u, v, w} : Finset (Fin 3)) ⊆ σ := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard := (Finset.card_le_card hsub).trans hσ.2
  rw [h2 u v w huv hvw] at hcard
  omega

/-- The cyclic relation is contained in no transitive irreflexive relation on the three
vertices, in particular in no total order of the vertices. -/
theorem not_cyclic_le_of_isStrictOrder (t : Fin 3 → Fin 3 → Prop) [IsStrictOrder (Fin 3) t] :
    ¬ ∀ v w : Fin 3, w = v + 1 → t v w := fun h =>
  irrefl (r := t) 0 (_root_.trans (_root_.trans (h 0 1 rfl) (h 1 2 rfl)) (h 2 0 rfl))

/-- Something that fails: the cyclic relation does not order the full triangle, on whose three
vertices it is not transitive. -/
theorem not_isVertexOrder_cyclic_triangle :
    ¬ (skeleton (Fin 3) 2).IsVertexOrder fun v w => w = v + 1 := fun h => by
  have h1 := (h Finset.univ ⟨Finset.univ_nonempty, by simp⟩).2.1 0 (Finset.mem_univ _) 1
    (Finset.mem_univ _) 2 (Finset.mem_univ _) rfl rfl
  exact absurd h1 (by decide)

/-- Something that fails: the empty relation does not order an edge, whose two vertices it
leaves uncompared. -/
theorem not_isVertexOrder_empty_edge :
    ¬ (skeleton (Fin 2) 1).IsVertexOrder fun _ _ => False := fun h =>
  ((h Finset.univ ⟨Finset.univ_nonempty, by simp⟩).2.2 0 (Finset.mem_univ _) 1
    (Finset.mem_univ _) (by decide)).elim id id

/-- Something that fails: the orders are strict.  The relation `≤` does not order a point. -/
theorem not_isVertexOrder_le_point : ¬ (skeleton (Fin 1) 0).IsVertexOrder (· ≤ ·) := fun h =>
  (h Finset.univ ⟨Finset.univ_nonempty, by simp⟩).1 0 (Finset.mem_univ _) le_rfl

end VertexOrder

/-! ### Simplicial maps -/

section Simplicial

variable [DecidableEq V] [DecidableEq W] {K : PreAbstractSimplicialComplex U}
  {L : PreAbstractSimplicialComplex V} {M : PreAbstractSimplicialComplex W}
  {r : U → U → Prop} {s : V → V → Prop} {t : W → W → Prop}

/-- The identity of a complex with ordered simplices is a simplicial map, and the identity is
simplicial only for such complexes. -/
theorem isSimplicial_id_iff {K : PreAbstractSimplicialComplex V} {r : V → V → Prop} :
    K.IsSimplicial r K r id ↔ K.IsVertexOrder r :=
  ⟨fun h => h.1, fun h => ⟨h, h, isCombinatorial_id_iff.2 le_rfl, fun _ _ _ _ _ _ hvw =>
    Or.inr hvw⟩⟩

/-- Simplicial maps compose. -/
theorem IsSimplicial.comp {f : U → V} {g : V → W} (hf : K.IsSimplicial r L s f)
    (hg : L.IsSimplicial s M t g) : K.IsSimplicial r M t (g ∘ f) := by
  refine ⟨hf.1, hg.2.1, IsCombinatorial.comp hf.2.2.1 hg.2.2.1, fun σ hσ v hv w hw hvw => ?_⟩
  rcases hf.2.2.2 σ hσ v hv w hw hvw with h | h
  · exact Or.inl (congrArg g h)
  · exact hg.2.2.2 _ (hf.2.2.1 σ hσ) _ (Finset.mem_image_of_mem f hv) _
      (Finset.mem_image_of_mem f hw) h

/-- Only the values at the vertices matter: two maps that agree on every vertex of `K` are
simplicial together. -/
theorem isSimplicial_congr {f g : U → V} (h : ∀ v, {v} ∈ K.faces → f v = g v) :
    K.IsSimplicial r L s f ↔ K.IsSimplicial r L s g := by
  have hmem : ∀ σ ∈ K.faces, ∀ v ∈ σ, f v = g v := fun σ hσ v hv =>
    h v ((K.isRelLowerSet_faces hσ).2 (Finset.singleton_subset_iff.2 hv)
      (Finset.singleton_nonempty v))
  simp only [IsSimplicial, isCombinatorial_congr h]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  refine forall₂_congr fun σ hσ => forall₂_congr fun v hv => forall₂_congr fun w hw => ?_
  rw [hmem σ hσ v hv, hmem σ hσ w hw]

/-- **Strictness on a simplex that is not collapsed.**  A simplicial map that is injective on a
simplex `σ` carries the order of `σ` to the order of its image: `v < w` gives `f v < f w`. -/
theorem IsSimplicial.lt_of_injOn {f : U → V} (hf : K.IsSimplicial r L s f) {σ : Finset U}
    (hσ : σ ∈ K.faces) (hinj : Set.InjOn f σ) {v w : U} (hv : v ∈ σ) (hw : w ∈ σ)
    (hvw : r v w) : s (f v) (f w) := by
  rcases hf.2.2.2 σ hσ v hv w hw hvw with h | h
  · have hvw' : v = w := hinj hv hw h
    subst hvw'
    exact absurd hvw ((hf.1 σ hσ).1 v hv)
  · exact h

end Simplicial

section LinearOrder

variable [LinearOrder V] [LinearOrder W] {K : PreAbstractSimplicialComplex V}
  {L : PreAbstractSimplicialComplex W}

/-- **Total orders of the vertices.**  When the vertices of `K` and of `L` are totally ordered,
the simplicial maps are the combinatorial maps that are monotone on every simplex. -/
theorem isSimplicial_lt_iff {f : V → W} :
    K.IsSimplicial (· < ·) L (· < ·) f ↔
      K.IsCombinatorial L f ∧ ∀ σ ∈ K.faces, MonotoneOn f σ := by
  constructor
  · rintro ⟨-, -, hf, h⟩
    refine ⟨hf, fun σ hσ v hv w hw hvw => ?_⟩
    rcases hvw.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (h σ hσ v hv w hw hlt).elim le_of_eq le_of_lt
  · rintro ⟨hf, h⟩
    exact ⟨isVertexOrder_lt K, isVertexOrder_lt L, hf, fun σ hσ v hv w hw hvw =>
      (h σ hσ hv hw hvw.le).eq_or_lt⟩

/-- **Full simplices.**  Between the full simplices on totally ordered vertex sets the
simplicial maps are the monotone maps of the vertices. -/
theorem isSimplicial_top_iff {f : V → W} :
    (⊤ : PreAbstractSimplicialComplex V).IsSimplicial (· < ·) ⊤ (· < ·) f ↔ Monotone f := by
  rw [isSimplicial_lt_iff]
  constructor
  · rintro ⟨-, h⟩ v w hvw
    exact h {v, w} (Finset.insert_nonempty _ _) (by simp) (by simp) hvw
  · exact fun h => ⟨isCombinatorial_top f, fun σ _ => h.monotoneOn _⟩

end LinearOrder

/-! ### The standard ordered simplices -/

section Examples

/-- **Face maps.**  The four inclusions of the standard ordered triangle `(012)` as a face of
the standard ordered tetrahedron `(0123)`, the increasing maps that omit a vertex `i`, are
simplicial, and they are strictly increasing. -/
theorem isSimplicial_succAbove (i : Fin 4) :
    (skeleton (Fin 3) 2).IsSimplicial (· < ·) (skeleton (Fin 4) 3) (· < ·) i.succAbove ∧
      StrictMono i.succAbove :=
  ⟨isSimplicial_lt_iff.2 ⟨fun _ hσ => ⟨Finset.image_nonempty.2 hσ.1,
      (Finset.card_le_univ _).trans (by simp)⟩,
    fun _ _ => (Fin.strictMono_succAbove i).monotone.monotoneOn _⟩, Fin.strictMono_succAbove i⟩

/-- **Degeneracy maps.**  The three increasing maps of the standard ordered tetrahedron
`(0123)` onto the standard ordered triangle `(012)`, which identify the vertices `i` and
`i + 1`, are simplicial: a simplicial map may collapse a simplex, the order being respected in
the weak sense only. -/
theorem isSimplicial_predAbove (i : Fin 3) :
    (skeleton (Fin 4) 3).IsSimplicial (· < ·) (skeleton (Fin 3) 2) (· < ·) i.predAbove ∧
      i.predAbove i.castSucc = i.predAbove i.succ :=
  ⟨isSimplicial_lt_iff.2 ⟨fun _ hσ => ⟨Finset.image_nonempty.2 hσ.1,
      (Finset.card_le_univ _).trans (by simp)⟩,
    fun _ _ => (Fin.predAbove_right_monotone i).monotoneOn _⟩, by simp⟩

/-- Something that fails: the exchange of the vertices `0` and `1` of the standard ordered
tetrahedron is a combinatorial map, and it is not simplicial, as it reverses the order of the
edge `(01)`. -/
theorem not_isSimplicial_swap_tetrahedron :
    (skeleton (Fin 4) 3).IsCombinatorial (skeleton (Fin 4) 3) (Equiv.swap 0 1) ∧
      ¬ (skeleton (Fin 4) 3).IsSimplicial (· < ·) (skeleton (Fin 4) 3) (· < ·)
        (Equiv.swap 0 1) := by
  refine ⟨fun _ hσ => ⟨Finset.image_nonempty.2 hσ.1, (Finset.card_le_univ _).trans (by simp)⟩,
    fun h => ?_⟩
  have h1 := h.2.2.2 {0, 1} ⟨Finset.insert_nonempty _ _, by decide⟩ 0 (by simp) 1 (by simp)
    (by decide)
  revert h1
  decide

/-- The order is compared inside the simplices only: the exchange of the two points of the
complex that consists of two isolated vertices `0 < 1` is simplicial. -/
theorem isSimplicial_swap_points :
    (skeleton (Fin 2) 0).IsSimplicial (· < ·) (skeleton (Fin 2) 0) (· < ·) (Equiv.swap 0 1) := by
  refine ⟨isVertexOrder_lt _, isVertexOrder_lt _, fun σ hσ => ⟨Finset.image_nonempty.2 hσ.1,
    Finset.card_image_le.trans hσ.2⟩, fun σ hσ v hv w hw hvw => ?_⟩
  have hvw' : v = w := Finset.card_le_one.1 hσ.2 v hv w hw
  exact absurd hvw (hvw' ▸ lt_irrefl v)

/-- The rotation `v ↦ v + 1` of the boundary of the triangle is simplicial for the cyclic orders
`0 < 1 < 2 < 0` of the edges. -/
theorem isSimplicial_rotation_cyclic :
    (skeleton (Fin 3) 1).IsSimplicial (fun v w => w = v + 1) (skeleton (Fin 3) 1)
      (fun v w => w = v + 1) (· + 1) :=
  ⟨isVertexOrder_cyclic_boundary, isVertexOrder_cyclic_boundary, fun _ hσ =>
    ⟨Finset.image_nonempty.2 hσ.1, Finset.card_image_le.trans hσ.2⟩, fun _ _ _ _ _ _ hvw =>
    Or.inr (congrArg (· + 1) hvw)⟩

/-- Something that fails: the rotation of the boundary of the triangle is a combinatorial map
that is not simplicial for the standard orders `0 < 1 < 2`: it sends the edge `1 < 2` to the
edge `2, 0`, against the order. -/
theorem not_isSimplicial_rotation_lt :
    (skeleton (Fin 3) 1).IsCombinatorial (skeleton (Fin 3) 1) (· + 1) ∧
      ¬ (skeleton (Fin 3) 1).IsSimplicial (· < ·) (skeleton (Fin 3) 1) (· < ·) (· + 1) := by
  refine ⟨fun _ hσ => ⟨Finset.image_nonempty.2 hσ.1, Finset.card_image_le.trans hσ.2⟩,
    fun h => ?_⟩
  have h1 := h.2.2.2 {1, 2} ⟨Finset.insert_nonempty _ _, by decide⟩ 1 (by simp) 2 (by simp)
    (by decide)
  revert h1
  decide

/-- Something that fails: the complexes must be simplicial complexes.  The identity of the full
triangle is not simplicial for the cyclic relation, which does not order the triangle, and the
identity of an edge is not simplicial when its two vertices are left uncompared. -/
theorem not_isSimplicial_id_of_not_isVertexOrder :
    ¬ (skeleton (Fin 3) 2).IsSimplicial (fun v w => w = v + 1) (skeleton (Fin 3) 2)
        (fun v w => w = v + 1) id ∧
      ¬ (skeleton (Fin 2) 1).IsSimplicial (fun _ _ => False) (skeleton (Fin 2) 1)
        (fun _ _ => False) id :=
  ⟨fun h => not_isVertexOrder_cyclic_triangle h.1, fun h => not_isVertexOrder_empty_edge h.1⟩

/-- Something that fails: the orders of the simplices are strict.  The identity of a point is
not simplicial for the relation `≤`, which is not irreflexive on the point. -/
theorem not_isSimplicial_id_le_point :
    ¬ (skeleton (Fin 1) 0).IsSimplicial (· ≤ ·) (skeleton (Fin 1) 0) (· ≤ ·) id :=
  fun h => not_isVertexOrder_le_point h.1

end Examples

/-! ### The earlier notions of the library -/

section Earlier

variable [DecidableEq W]

/-- `IsCombinatorial` is the combinatorial map of
`Canon.Topology.PiecewiseLinear.SimplicialManifold`. -/
theorem isCombinatorial_iff_isCombinatorialMap (K : PreAbstractSimplicialComplex V)
    (L : PreAbstractSimplicialComplex W) (f : V → W) :
    K.IsCombinatorial L f ↔ K.IsCombinatorialMap L f :=
  Iff.rfl

/-- An `OrderedSimplicialComplex` is a complex with a relation that orders its simplices. -/
theorem isVertexOrder_orderedSimplicialComplex (K : OrderedSimplicialComplex V) :
    K.toPreAbstractSimplicialComplex.IsVertexOrder K.lt := fun σ hσ =>
  ⟨fun v _ => K.irrefl v, K.trans σ hσ, K.total σ hσ⟩

/-- `IsSimplicial` is the simplicial map of ordered simplicial complexes of
`Canon.Topology.PiecewiseLinear.SimplicialManifold`, in which the relation is supported on the
pairs of vertices of a common simplex. -/
theorem isSimplicial_iff_isSimplicialMap (K : OrderedSimplicialComplex V)
    (L : OrderedSimplicialComplex W) (f : V → W) :
    K.toPreAbstractSimplicialComplex.IsSimplicial K.lt L.toPreAbstractSimplicialComplex L.lt f ↔
      K.IsSimplicialMap L f := by
  constructor
  · rintro ⟨-, -, hf, h⟩
    refine ⟨hf, fun v w hvw => ?_⟩
    obtain ⟨σ, hσ, hv, hw⟩ := K.exists_mem_of_lt hvw
    exact h σ hσ v hv w hw hvw
  · rintro ⟨hf, h⟩
    exact ⟨isVertexOrder_orderedSimplicialComplex K, isVertexOrder_orderedSimplicialComplex L, hf,
      fun _ _ v _ w _ => h v w⟩

end Earlier

end SimplicialMapSanity

end PreAbstractSimplicialComplex
