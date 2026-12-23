/-
Tests for the coboundaries added to colourings of H-triangulations.
-/
import Canon.Lemmas.Links3.Triangulation.Coboundary
import Canon.Published3.Triangulation.Coboundary

/-!
# Tests for the coboundaries added to colourings

* The colourings that represent a cohomology class are exactly those that differ by a coboundary.
* The cochains act on the colourings as a group, constant cochains trivially.
* A cochain at one vertex changes the edges at this vertex only. So the values of a colouring at a
  vertex can be moved out of a small symmetric set, as the source does.
-/

namespace Published3.HTriangulation

open TuraevViro

variable {M : Type*} [TopologicalSpace M] {L : Set M} {H : HTriangulation M L}
  {G : Type*} [AddCommGroup G]

/-- Property. Another colouring represents the class of `Φ` exactly if it is `Φ + δc` for some `c`.
-/
theorem represents_iff_exists_addCoboundary {Φ Φ' : H.Colouring G} {φ : FirstCohomologyClass M G}
    (h : Φ.Represents φ) : Φ'.Represents φ ↔ ∃ c, Φ' = addCoboundary Φ c :=
  represents_iff_addCoboundary h

/-- Property. Adding two coboundaries is adding that of the sum. -/
theorem addCoboundary_addCoboundary (Φ : H.Colouring G) (c d : H.tri.Vertex → G) :
    addCoboundary (addCoboundary Φ c) d = addCoboundary Φ (c + d) :=
  SpineCalculus.colouring_ext fun t a b => by
    simp only [addCoboundary, Pi.add_apply]
    abel

/-- Value. A constant cochain has the coboundary `0`. -/
theorem addCoboundary_const (Φ : H.Colouring G) (g : G) : addCoboundary Φ (fun _ => g) = Φ :=
  SpineCalculus.colouring_ext fun t a b => by simp [addCoboundary]

/-- The ends of an edge are different vertices. -/
theorem vertex_ne_vertex (t : H.tri.Tet) {a b : Fin 4} (hab : a ≠ b) :
    vertex H t b ≠ vertex H t a := fun h =>
  hab (SpineCalculus.cornerPoint_injective H.quasiRegular t (vertex_eq_iff.1 h)).symm

variable [DecidableEq H.tri.Vertex]

/-- Value. A cochain with the value `g` at one vertex takes `g` from the edges that leave the vertex
and adds it to those that enter it. -/
theorem addCoboundary_single (Φ : H.Colouring G) (t : H.tri.Tet) {a b : Fin 4} (hab : a ≠ b)
    (g : G) :
    (addCoboundary Φ (Pi.single (vertex H t a) g)).value t a b = Φ.value t a b - g ∧
      (addCoboundary Φ (Pi.single (vertex H t a) g)).value t b a = Φ.value t b a + g := by
  have h := vertex_ne_vertex t hab
  constructor <;> simp [addCoboundary, h, sub_eq_add_neg]

/-- Value. The edges between other vertices keep their values. -/
theorem addCoboundary_single_of_ne (Φ : H.Colouring G) {v : H.tri.Vertex} {t : H.tri.Tet}
    {a b : Fin 4} (ha : vertex H t a ≠ v) (hb : vertex H t b ≠ v) (g : G) :
    (addCoboundary Φ (Pi.single v g)).value t a b = Φ.value t a b := by
  simp [addCoboundary, ha, hb]

/-- Property. If `g` lies in no set `Φ(e) + X`, for a symmetric set `X` and the edges `e` that leave
the vertex `v`, then after adding the coboundary of `g` at `v` no edge that leaves `v` has a value
in `X`. -/
theorem addCoboundary_single_notMem (Φ : H.Colouring G) {X : Set G} (hX : ∀ x ∈ X, -x ∈ X)
    (v : H.tri.Vertex) (g : G)
    (hg : ∀ t a b, a ≠ b → vertex H t a = v → ∀ x ∈ X, g ≠ Φ.value t a b + x)
    (t : H.tri.Tet) {a b : Fin 4} (hab : a ≠ b) (ha : vertex H t a = v) :
    (addCoboundary Φ (Pi.single v g)).value t a b ∉ X := by
  subst ha
  rw [(addCoboundary_single Φ t hab g).1]
  exact fun h => hg t a b hab rfl _ (hX _ h) (by abel)

end Published3.HTriangulation
