/-
Decorated representations of a triangulated manifold and their Ptolemy coordinates.
-/
import Canon.Ptolemy.BoundaryUnipotent
import Canon.Ptolemy.Corners
import Canon.Ptolemy.Variety

/-!
# Decorated representations

Let a gluing `g` of tetrahedra be mapped, off its vertices, into a space `Y` by `ι`; the case in
view is that of a triangulation of a 3-manifold with its boundary components collapsed, mapped
into the manifold by `TetrahedralGluing.toManifold`. A tetrahedron of the triangulation lifted
to the universal cover is a tetrahedron `t` together with a homotopy class of paths from the base
point to its barycentre, and across a face it meets the lift reached by the path through the
centre of that face. A decoration assigns a coset of `N` to the vertices of the lifted
triangulation, equivariantly for a representation; it has Ptolemy coordinates, the determinants
of the matrices of initial columns of representatives.

## Main definitions

* `Ptolemy.DecoratedRepresentation`: a representation with a decoration.
* `Ptolemy.DecoratedRepresentation.IsGeneric`: all determinants are nonzero.
* `Ptolemy.DecoratedRepresentation.HasCoordinates`: its Ptolemy coordinates.
* `Ptolemy.DecoratedRepresentation.Equivalent`: simultaneous conjugation.
-/

noncomputable section

open Set Topology Matrix
open scoped unitInterval

universe u v

namespace TetrahedralGluing

variable {τ : Type v} (g : TetrahedralGluing τ)

/-- The barycentre of the standard tetrahedron. -/
def simplexCentre : stdSimplex ℝ (Fin 4) :=
  ⟨fun _ => 1 / 4, fun _ => by norm_num, by norm_num⟩

/-- The point of the segment from the barycentre to the centre of the face opposite `a` at
time `s`. -/
def towardsFace (a : Fin 4) (s : I) : stdSimplex ℝ (Fin 4) :=
  ⟨fun i => (1 - (s : ℝ)) / 4 + if i = a then 0 else (s : ℝ) / 3, fun i => by
    have := s.2.1; have := s.2.2
    dsimp only
    split_ifs <;> linarith, by
    fin_cases a <;> simp [Fin.sum_univ_four] <;> ring⟩

lemma towardsFace_ne_one (a : Fin 4) (s : I) (i : Fin 4) :
    (towardsFace a s : Fin 4 → ℝ) i ≠ 1 := by
  have := s.2.1; have := s.2.2
  change (1 - (s : ℝ)) / 4 + (if i = a then (0 : ℝ) else (s : ℝ) / 3) ≠ 1
  split_ifs <;> linarith

/-- The barycentre of a tetrahedron, in the complement of the vertices. -/
def centre (t : τ) : ↥(g.idealVerticesᶜ) :=
  ⟨Quot.mk _ ⟨t, simplexCentre⟩,
    not_mem_idealVertices g fun _ => show (1 : ℝ) / 4 ≠ 1 by norm_num⟩

/-- The segment from the barycentre of a tetrahedron to the centre of one of its faces. -/
def toFaceCentre (f : τ × Fin 4) : Path (g.centre f.1)
    ⟨Quot.mk _ ⟨f.1, towardsFace f.2 1⟩, not_mem_idealVertices g (towardsFace_ne_one _ _)⟩ where
  toFun s := ⟨Quot.mk _ ⟨f.1, towardsFace f.2 s⟩,
    not_mem_idealVertices g (towardsFace_ne_one _ _)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_quot_mk.comp (continuous_sigmaMk.comp ?_)) _
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    by_cases h : i = f.2 <;> simp [h] <;> fun_prop
  source' := Subtype.ext (congrArg (Quot.mk _) (congrArg (Sigma.mk f.1)
    (Subtype.ext (funext fun i => by simp [towardsFace, simplexCentre]))))
  target' := rfl

lemma faceCentre_eq (f : τ × Fin 4) :
    (⟨Quot.mk _ ⟨f.1, towardsFace f.2 1⟩, not_mem_idealVertices g (towardsFace_ne_one _ _)⟩ :
        ↥(g.idealVerticesᶜ)) =
      ⟨Quot.mk _ ⟨(g.partner f).1, towardsFace (g.partner f).2 1⟩,
        not_mem_idealVertices g (towardsFace_ne_one _ _)⟩ := by
  refine Subtype.ext (Quot.sound ⟨f.2, ?_, rfl, fun c => ?_⟩)
  · change (1 - ((1 : I) : ℝ)) / 4 + (if f.2 = f.2 then (0 : ℝ) else _) = 0
    simp
  · change (1 - ((1 : I) : ℝ)) / 4 + (if _ = _ then (0 : ℝ) else _) =
      (1 - ((1 : I) : ℝ)) / 4 + (if c = f.2 then (0 : ℝ) else _)
    simp [← g.vertexMap_self f]

/-- The path from the barycentre of a tetrahedron through the centre of a face to the barycentre
of the tetrahedron across that face. -/
def crossing (f : τ × Fin 4) : Path (g.centre f.1) (g.centre (g.partner f).1) :=
  (g.toFaceCentre f).trans ((g.toFaceCentre (g.partner f)).symm.cast (g.faceCentre_eq f) rfl)

end TetrahedralGluing

namespace Ptolemy

variable {Y : Type u} [TopologicalSpace Y] {τ : Type v}

/-- The matrix of the first `t₀` columns of `A₀`, then the first `t₁` columns of `A₁`, and so on,
for natural numbers with sum `n`. -/
def columnsMatrix {n : ℕ} (A : Fin 4 → Matrix (Fin n) (Fin n) ℂ) (t : Fin 4 → ℕ)
    (ht : ∑ i, t i = n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun r k =>
    A (finSigmaFinEquiv.symm (Fin.cast ht.symm k)).1 r
      (Fin.castLE ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)).trans
        ht.le) (finSigmaFinEquiv.symm (Fin.cast ht.symm k)).2)

/-- A decorated representation for a gluing `g` mapped off its vertices into `Y` by `ι`: a
representation `rep` of `π₁(Y, y₀)` in `SL(n, ℂ)` and an equivariant assignment of cosets of `N`
to the vertices of the lifted triangulation. A lifted tetrahedron is a tetrahedron `t` with a
homotopy class `ξ` of paths from `y₀` to its barycentre, and `coset t ξ i` is the coset at its
vertex `i`; a loop `p` acts on lifts by `ξ ↦ p⁻¹ ξ`, as `π₁` multiplies `p q` as `q` followed
by `p`.

See more: gtz-complex-volume-sl p.16
Convention: stated for any space and map, the source's case being a connected manifold and the inclusion `TetrahedralGluing.toManifold`; a function of the vertices is given as one of lifted tetrahedron and label that agrees across every face; unipotence on the boundary is a separate condition. -/
structure DecoratedRepresentation (g : TetrahedralGluing τ) (ι : C(↥(g.idealVerticesᶜ), Y))
    (y₀ : Y) (n : ℕ) where
  /-- The representation. -/
  rep : FundamentalGroup Y y₀ →* SpecialLinearGroup (Fin n) ℂ
  /-- The coset at each vertex of each lifted tetrahedron. -/
  coset : ∀ t : τ, Path.Homotopic.Quotient y₀ (ι (g.centre t)) → Fin 4 →
    SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n
  /-- Two lifted tetrahedra across a face have the same cosets at their common vertices. -/
  coset_crossing : ∀ (f : τ × Fin 4) (ξ : Path.Homotopic.Quotient y₀
      (ι (g.centre f.1))) (i : Fin 4), i ≠ f.2 →
    coset (g.partner f).1
        (ξ.trans ⟦(g.crossing f).map ι.continuous⟧) (g.vertexMap f i) =
      coset f.1 ξ i
  /-- The assignment is equivariant. -/
  coset_equivariant : ∀ (p : FundamentalGroup Y y₀) (t : τ) (ξ : Path.Homotopic.Quotient y₀
      (ι (g.centre t))) (i : Fin 4),
    coset t ((FundamentalGroup.toPath p⁻¹).trans ξ) i = rep p • coset t ξ i

namespace DecoratedRepresentation

variable {g : TetrahedralGluing τ} {ι : C(↥(g.idealVerticesᶜ), Y)} {y₀ : Y} {n : ℕ}

/-- The decoration is generic: in every lifted tetrahedron, for every choice of representatives
of its four cosets and every tuple `t` of natural numbers with sum `n`, the first `tᵢ` columns
of the representatives together have nonzero determinant.

See more: gtz-complex-volume-sl p.17 -/
def IsGeneric (d : DecoratedRepresentation g ι y₀ n) : Prop :=
  ∀ t ξ (A : Fin 4 → SpecialLinearGroup (Fin n) ℂ),
    (∀ i, (A i : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) = d.coset t ξ i) →
    ∀ (p : Fin 4 → ℕ) (hp : ∑ i, p i = n), (columnsMatrix (fun i => ↑(A i)) p hp).det ≠ 0

/-- The numbers `c` are the Ptolemy coordinates of the decoration: on each tetrahedron, at each
non-vertex integral point `p`, the determinant of the first `pᵢ` columns of representatives, for
every lift and every choice of representatives.

See more: gtz-complex-volume-sl p.17
Convention: asked of every lift and every choice of representatives, so that no choice is built in; that they agree is a property. -/
def HasCoordinates (d : DecoratedRepresentation g ι y₀ n) (c : τ → Index n → ℂ) : Prop :=
  ∀ t ξ (A : Fin 4 → SpecialLinearGroup (Fin n) ℂ),
    (∀ i, (A i : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) = d.coset t ξ i) →
    ∀ p : Index n, c t p = (columnsMatrix (fun i => ↑(A i)) p.1 p.2.1).det

/-- Two decorated representations are equivalent if they agree up to simultaneous conjugation:
one is the other conjugated by an element `a` of `SL(n, ℂ)`, the cosets being moved by `a`. This
is what the parametrisation by the Ptolemy variety distinguishes.

See more: gtz-complex-volume-sl p.16
See more: gtz-complex-volume-sl p.34
Convention: equivalent means equal up to conjugation, which the note after the definitions of p.16 counts as the same decoration and which p.34 parametrises; the source's coarser equivalence through vertex stabilisers is another notion and is not meant. -/
def Equivalent (d d' : DecoratedRepresentation g ι y₀ n) : Prop :=
  ∃ a : SpecialLinearGroup (Fin n) ℂ, (∀ p, d'.rep p = a * d.rep p * a⁻¹) ∧
    ∀ t ξ i, d'.coset t ξ i = a • d.coset t ξ i

end DecoratedRepresentation

end Ptolemy

end
