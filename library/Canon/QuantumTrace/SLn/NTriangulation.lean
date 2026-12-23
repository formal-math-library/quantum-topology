/-
The n-triangulation of an ideal triangulation and its Fock–Goncharov quantum torus.
-/
import Canon.Surface.IdealTriangulation
import Canon.Skein.QuantumTorus
import Canon.Lemmas.Skein.QuantumTorus
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# The `n`-triangulation and the Fock–Goncharov quantum torus

Each face of an ideal triangulation is cut into `n²` small triangles.  Their vertices, the three
corners left out, are the small vertices; those of the glued faces that lie at the same point of
the surface are one vertex of the surface.  The quiver of a face has an arrow along every side of
a small triangle between two small vertices, in the direction of the parallel side of the face,
of weight `2` inside the face and `1` on its sides, and the matrix of the surface is the sum of
the matrices of the faces.

## Main definitions

* `Surface.SmallVertex n`, `Surface.triangleQuiver n`: small vertices of a triangle and the
  matrix of its quiver.
* `Surface.IdealTriangulation.smallVertices n`, `smallVertex`: the small vertices of the surface.
* `Surface.IdealTriangulation.nForm n`, `exchangeForm n`: the skew form of the surface and the
  Fock–Goncharov exchange form, which counts the internal edges only.
* `Skein.FockGoncharovTorus R ω lam n`, `Skein.FockGoncharovTorus.cutting`: the quantum torus
  and the map induced by cutting.
-/

noncomputable section

namespace Surface

/-- A small vertex of the `n`-triangulated triangle, by its barycentric coordinates: three
natural numbers smaller than `n` with sum `n`, the three corners being excluded.

Convention: the coordinates are numbered like the vertices of the library's triangle, counterclockwise; the source numbers v₁, v₂, v₃ clockwise, so its (i, j, k) is (b 0, b 2, b 1) here. -/
abbrev SmallVertex (n : ℕ) : Type :=
  {b : Fin 3 → Fin n // (b 0 : ℕ) + b 1 + b 2 = n}

variable {n : ℕ}

/-- There is an arrow from the small vertex `v` to the small vertex `w` parallel to the side `m`,
which runs from the vertex `m` to the vertex `m + 1`: one step is taken away from the corner `m`
and towards the corner `m + 1`. -/
def SmallVertex.IsArrow (m : Fin 3) (v w : SmallVertex n) : Prop :=
  (w.1 m : ℕ) + 1 = v.1 m ∧ (w.1 (m + 1) : ℕ) = v.1 (m + 1) + 1 ∧
    (w.1 (m + 2) : ℕ) = v.1 (m + 2)

instance (m : Fin 3) (v w : SmallVertex n) : Decidable (SmallVertex.IsArrow m v w) := by
  unfold SmallVertex.IsArrow
  infer_instance

/-- The weight of an arrow parallel to the side `m` that starts at `v`: `1` on that side, where
the coordinate of the opposite corner is `0`, and `2` inside the triangle. -/
def SmallVertex.weight (m : Fin 3) (v : SmallVertex n) : ℤ :=
  if (v.1 (m + 2) : ℕ) = 0 then 1 else 2

/-- The matrix of the weighted quiver of the `n`-triangulated triangle: the weight of the arrow
from `v` to `w` minus that of the arrow from `w` to `v`, the arrows being parallel to and directed
like the counterclockwise sides, of weight `1` on the sides and `2` inside. -/
def triangleQuiver (v w : SmallVertex n) : ℤ :=
  ∑ m : Fin 3, ((if v.IsArrow m w then v.weight m else 0) -
    if w.IsArrow m v then w.weight m else 0)

/-- The exchange matrix of the triangle: one for an arrow inside the triangle from `v` to `w`,
minus one for one from `w` to `v`; the arrows along the sides are left out. -/
def triangleExchange (v w : SmallVertex n) : ℤ :=
  ∑ m : Fin 3, ((if v.IsArrow m w ∧ (v.1 (m + 2) : ℕ) ≠ 0 then 1 else 0) -
    if w.IsArrow m v ∧ (w.1 (m + 2) : ℕ) ≠ 0 then 1 else 0)

/-- The point of the ideal triangle with the barycentric coordinates `b k / n`. -/
def SmallVertex.point (b : SmallVertex n) : idealTriangle :=
  ⟨fun k => (b.1 k : ℝ) / n, by
    have hn : (0 : ℝ) < n := by
      have := (b.1 0).isLt
      exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) this
    refine ⟨⟨fun k => by positivity, ?_⟩, fun k h => ?_⟩
    · rw [Fin.sum_univ_three, ← add_div, ← add_div, div_eq_one_iff_eq hn.ne']
      exact_mod_cast b.2
    · rw [div_eq_one_iff_eq hn.ne'] at h
      exact (b.1 k).isLt.ne (by exact_mod_cast h)⟩

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*} (lam : IdealTriangulation S F E) (n)

/-- The set of small vertices of the `n`-triangulation of an ideal triangulation: the points of
the surface that a face's characteristic map gives to its small vertices.  Small vertices on
glued sides give the same point.

See more: le-yu-quantum-traces-sl p.64 -/
def smallVertices : Set S :=
  Set.range fun p : F × SmallVertex n => lam.faceMap p.1 p.2.point

variable {n}

/-- The small vertex of the surface given by the small vertex `b` of the face `f`. -/
def smallVertex (f : F) (b : SmallVertex n) : lam.smallVertices n :=
  ⟨lam.faceMap f b.point, ⟨(f, b), rfl⟩⟩

variable (n) [Fintype F]

/-- The skew form of the weighted quiver of the `n`-triangulation, the sum over the faces of the
forms of their quivers: on the basis vectors it is Lê and Yu's matrix of the triangulation, in
which the arrows along an interior edge cancel.

See more: le-yu-quantum-traces-sl p.64 -/
def nForm : (lam.smallVertices n → ℤ) →+ (lam.smallVertices n → ℤ) →+ ℤ :=
  AddMonoidHom.mk'
    (fun a => AddMonoidHom.mk'
      (fun b => ∑ f : F, ∑ v : SmallVertex n, ∑ w : SmallVertex n,
        triangleQuiver v w * a (lam.smallVertex f v) * b (lam.smallVertex f w))
      (fun b b' => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]))
    (fun a a' => by
      refine AddMonoidHom.ext fun b => ?_
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, Pi.add_apply, mul_add, add_mul,
        Finset.sum_add_distrib])

/-- There are finitely many small vertices. -/
instance : Finite (lam.smallVertices n) :=
  (Set.finite_range fun p : F × SmallVertex n => lam.faceMap p.1 p.2.point).to_subtype

/-- A finite enumeration of the small vertices. -/
instance : Fintype (lam.smallVertices n) :=
  Fintype.ofFinite _

/-- The Fock–Goncharov exchange form of the `n`-triangulation: on the vertices `p`, `q` it is the
number of internal edges from `p` to `q` less the number of those from `q` to `p`.  An edge of the
`n`-triangulation is internal if it does not lie on a side of a face, and it runs like the side of
its face parallel to it.  For a surface without boundary this is half of
`Surface.IdealTriangulation.nForm`.

See more: fock-goncharov-moduli-local-systems p.29
See more: fock-goncharov-moduli-local-systems p.28
Convention: p.28 orients internal edges only, so sides count 0 and Lê–Yu's weighted Q (nForm: 1 on sides, 2 inside) is twice this only without boundary; an edge runs like its parallel side, directed by the surface's orientation, drawn counterclockwise here and clockwise in the source's figure. -/
def exchangeForm :
    (lam.smallVertices n → ℤ) →+ (lam.smallVertices n → ℤ) →+ ℤ :=
  AddMonoidHom.mk'
    (fun a => AddMonoidHom.mk'
      (fun b => ∑ f : F, ∑ v : SmallVertex n, ∑ w : SmallVertex n,
        triangleExchange v w * a (lam.smallVertex f v) * b (lam.smallVertex f w))
      (fun b b' => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]))
    (fun a a' => by
      refine AddMonoidHom.ext fun b => ?_
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, Pi.add_apply, mul_add, add_mul,
        Finset.sum_add_distrib])

end IdealTriangulation

end Surface

namespace Skein

open Surface

variable (R : Type*) [CommRing R] {S : Type*} [TopologicalSpace S] {F E : Type*} [Fintype F]

/-- **The `n`-th root Fock–Goncharov quantum torus** of an ideal triangulation `lam`, at the unit
`ω = q^(1/(2n²))`: the quantum torus of the skew form `Surface.IdealTriangulation.nForm`, with
the Weyl normalised monomials `e k`, `k` an integer function of the small vertices.  The generator
of the vertex `u` is `x_u = e δ_u`, and `x_u x_v = ω^(2 Q(u, v)) x_v x_u`.

See more: le-yu-quantum-traces-sl p.53
See more: le-yu-quantum-traces-sl p.64
Convention: ω is the source's q-hat; on a surface without boundary Q is twice the Fock–Goncharov exchange matrix; F is assumed finite as a type, as it always is. -/
abbrev FockGoncharovTorus (ω : Rˣ) (lam : IdealTriangulation S F E) (n : ℕ) : Type _ :=
  QuantumTorus R ω (lam.nForm n)

namespace FockGoncharovTorus

variable {R} {S₀ : Type*} [TopologicalSpace S₀] {E₀ : Type*}
  {lam : IdealTriangulation S F E} {lam₀ : IdealTriangulation S₀ F E₀}

/-- The small vertex of `S` over which a small vertex of `S₀` lies, for a map `pr : S₀ → S` that
carries the faces of `lam₀` to those of `lam`. -/
def projectVertex {pr : S₀ → S} (h : ∀ f x, pr (lam₀.faceMap f x) = lam.faceMap f x) {n : ℕ}
    (v : lam₀.smallVertices n) : lam.smallVertices n :=
  ⟨pr v, by
    obtain ⟨⟨f, b⟩, hb⟩ := v.2
    exact ⟨(f, b), by simp only [← hb, h]⟩⟩

/-- **The cutting embedding of Fock–Goncharov tori.**  Let `pr : S₀ → S` carry each face of `lam₀`
to the same face of `lam`; if `S₀` is `S` cut along an edge `c` and `lam₀` is `lam` with `c`
replaced by its two copies, this is the gluing map.  The monomial with exponents `k` goes to the
monomial with exponents `k ∘ pr`: the generator of a vertex off `c` goes to the generator of the
same vertex, that of a vertex on `c` to the Weyl normalised product of its two copies.

See more: le-yu-quantum-traces-sl p.72
Convention: the embedding of the whole tori, which restricts to Θ_c on the balanced ones; a map carrying faces to the same faces says exactly that S is S₀ with some pairs of boundary edges glued, so S₀ is S cut along any set of interior edges, the source's Cut_c S when the set is one edge. -/
def cutting (ω : Rˣ) {pr : S₀ → S} (h : ∀ f x, pr (lam₀.faceMap f x) = lam.faceMap f x)
    (n : ℕ) : FockGoncharovTorus R ω lam n →ₐ[R] FockGoncharovTorus R ω lam₀ n :=
  QuantumTorus.lift
    (fun k => QuantumTorus.e ω (lam₀.nForm n) fun v => k (projectVertex h v))
    (fun a b => by
      rw [QuantumTorus.e_mul_e]
      have hv : ∀ (f : F) (c : SmallVertex n), projectVertex h (lam₀.smallVertex f c) = lam.smallVertex f c :=
        fun f c => Subtype.ext (h f _)
      have hab : lam₀.nForm n (fun v => a (projectVertex h v)) (fun v => b (projectVertex h v)) =
          lam.nForm n a b := by
        simp only [IdealTriangulation.nForm, AddMonoidHom.mk'_apply, hv]
      rw [hab]
      rfl)
    QuantumTorus.e_zero

end FockGoncharovTorus

end Skein
