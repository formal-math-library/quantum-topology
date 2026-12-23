/-
The relative Kauffman skein module of the cylinder over a disc: proof.
-/
import Canon.Skein.RelativeKauffman.Statements
import Canon.Lemmas.Algebra.AlgebraOfBilinear
import Canon.Lemmas.FurtherNotions.TransverseEnds.Quadruples
import Canon.Lemmas.FurtherNotions.TransverseEnds.Regions
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.Main
import Canon.Lemmas.Skein.RelativeKauffman.Stacking.Main
import Canon.Lemmas.Skein.RelativeKauffman.StraightTransverse
import Canon.Lemmas.Skein.RelativeKauffman.TrivialComponent

/-!
# The relative Kauffman skein module of `D² × I`: proof

In the relative Kauffman skein module of the cylinder with `2n` framed points on its lateral
surface the relations removing a trivial component hold.  The module is free of rank `(2n - 1)!!`:
the links of rectangles which join the framed points in pairs span it by the skein theory of
diagrams, and they are linearly independent because the Kauffman polynomials of their closures form
a matrix with nonzero determinant.  For framed points on the top and on the bottom of the cylinder
seen as a cube, stacking is a bilinear, associative product with a unit: the class of the stack of
two links that are straight near the framed points depends only on the classes of the two links and
satisfies the relations of the module in each of them.

The lemmas speak of relative links whose rectangles may touch the boundary of the cylinder.  Links,
isotopies and relations can be made transverse to it, so the module is the same.
-/

open scoped Manifold

namespace Skein

-- The statement reads Euclidean space as a manifold modelled on itself by `chartedSpaceSelf`, and
-- takes its smooth and its `C¹` structure from its analytic structure.  The lemma files imported
-- here bring other ways to the same structures: through the charted space of a topological
-- category, through the least smoothness needed for vector fields, and through the smooth
-- addition of a normed space.  The instances of the statement are given priority over these, so
-- that the statement below is the same term as in its own file.
attribute [local instance 2000] chartedSpaceSelf

attribute [local instance 10] instIsManifoldOfNatWithTopENatOfMinSmoothness
  instIsManifoldOfNatWithTopENatOfMinSmoothness_1 ContMDiffAdd.toIsManifold

/-- The theorem of Birman–Wenzl, J. Murakami and Morton–Traczyk on the relative Kauffman skein
module of the cylinder `D² × I` with `2n` framed points on `∂D² × I` (Theorem IX.10.3(i) of the
handbook): a trivial component is removed there at the cost of the factor `(a + a⁻¹) x⁻¹ - 1`, the
module has a basis with `(2n - 1)!!` elements, and for framed points on the top and on the bottom of
the cube stacking makes it an algebra.

Route: the handbook states the theorem without proof and attributes it to Birman–Wenzl,
J. Murakami and Morton–Traczyk.  It has two claims, the rank and the algebra, and the proof here
takes them in turn, after the relations which remove a trivial component.

The rectangles of the tangles of the statement are transverse to the boundary of the cylinder.  The
lemmas below speak of all relative links which respect the directions of the framed points, whether
transverse or not (`Skein.Directed.IsRelLink`).  The two modules are the same
(`Skein.IsMadeTransverse.exists_linearEquiv`), because links, isotopies and relations can be made
transverse by a push away from the boundary near the framed points
(`FurtherNotions.TransverseEnds.IsPushable.isMadeTransverse`).  Such a push exists because the cylinder
is convex (`FurtherNotions.TransverseEnds.isPushable_of_convex`).

A trivial component: it can be moved in the complement of the rest of the link to any place in the
interior of the cylinder.  Beside a rectangle of the link its relation comes from a curl, and a link
without rectangles is carried into a small ball, where the relation is the one of `ℝ³`
(`Skein.Directed.RelKauffmanSkeinModule.trivialComponentRelations_eq_bot_cylinder`).  So the module
is also its own quotient by the relations removing a trivial component, and the lemmas below speak
of this quotient.

The rank is `Skein.RelKauffmanCylinder.nonempty_basis`.  The argument behind it has two halves:
the `(2n - 1)!!` tangles without closed components which join the framed points in pairs span
the module, and they are linearly independent because the Kauffman polynomial separates them
after closing; the count of the matchings is `Skein.RelKauffmanCylinder.card_matchings` and the
algebra `Skein.RelKauffmanCylinder.nonempty_basis_of_det_ne_zero`.
Spanning (`Skein.RelKauffmanCylinder.exists_span`) is first proved for standard framed points
and the standard orientation (`Skein.RelKauffmanCylinder.exists_span_std`): a relative link is
isotopic to one whose rectangles are radial near their ends
(`Skein.RelKauffmanCylinder.exists_normal_form`), which is closed by strips outside the cylinder
to a family of bands with regular projection
(`Skein.RelKauffmanCylinder.exists_isGated_regular`); heights are chosen which put the arcs
between the framed points into disjoint layers, one above the other
(`Skein.RelKauffmanCylinder.exists_isLayering`); by induction on the number of crossings and
on the number of crossings which disagree with these heights
(`Skein.RelKauffmanCylinder.qmk_mem_span_of_isGated`), the Kauffman relation at such a crossing
expresses the link by one with a crossing changed and two with fewer crossings
(`Skein.RelKauffmanCylinder.exists_crossing_step`), and a link whose crossings all agree with
the heights is a multiple of one of the standard links of rectangles, by the relations of the
framing and of the trivial component (`Skein.RelKauffmanCylinder.exists_standard_tangles`).
Other framed points are reached by moving the framed points along the lateral surface
(`Skein.RelKauffmanCylinder.exists_motion`), which carries the module onto the module
(`Skein.RelKauffmanCylinder.exists_linearMap_of_motion`), and by renumbering them
(`Skein.RelKauffmanCylinder.exists_linearEquiv_relabel`); the other orientation by a reflection
(`Skein.RelKauffmanCylinder.exists_linearEquiv_mirror`).
Independence: for each way `m'` of joining the framed points in pairs, rectangles outside the
cylinder which join them so (`Skein.RelKauffmanCylinder.exists_isOuterSystem`) close a relative
link to a framed link of `ℝ³`, and the Kauffman polynomial of the closure, which exists with its
values on diagrams by `Skein.KauffmanSphere.exists_kauffman_value`, is a linear form on the
module (`Skein.RelKauffmanCylinder.exists_form`, through
`Skein.RelKauffmanCylinder.exists_classFunction_closure` and
`Skein.RelKauffmanCylinder.exists_linearMap_of_classFunction`); its value on the link of
rectangles of type `m` is a power of `a` times the value of a diagram with at most `n`
components, and with `n` components exactly if `m = m'`
(`Skein.RelKauffmanCylinder.exists_closure_matched`), so the determinant of the matrix of these
values does not vanish (`LinkPoly.KauffmanDescent.det_zpow_mul_value_ne_zero`).

The algebra is `Skein.RelKauffmanCylinder.exists_stackingProduct_of_isStackPts`, for the framed
points of the statement (`Skein.RelKauffmanCylinder.isStackPts_of_mirror`): the product of two
classes is the class of the stack of two representatives that are straight near the framed
points, where their rectangles run along the chords `x = 0`, `z` constant.
Straight representatives: an automorphism of the cylinder, isotopic to the identity, carries the
cones over the framed points to these chords (`Skein.RelKauffmanCylinder.exists_straightening`)
and so turns the normal forms of the rank, which are coned near the framed points
(`Skein.RelKauffmanCylinder.exists_isConedLink`,
`Skein.RelKauffmanCylinder.exists_eqvGen_conedStep`,
`Skein.RelKauffmanCylinder.exists_isConedQuadruple`,
`Skein.RelKauffmanCylinder.exists_isConedTwist`,
`Skein.RelKauffmanCylinder.exists_isConedTrivialUnion`), into straight ones: every relative
link is isotopic to a straight link
(`Skein.RelKauffmanCylinder.IsStackPts.exists_isStraightLink`), two straight links of one class
are joined by families of straight links
(`Skein.RelKauffmanCylinder.IsStackPts.exists_eqvGen_straightStep`), and every relation of the
module is, up to isotopy, one between straight links
(`Skein.RelKauffmanCylinder.IsStackPts.exists_isStraightQuadruple`,
`Skein.RelKauffmanCylinder.IsStackPts.exists_isStraightTwist`,
`Skein.RelKauffmanCylinder.IsStackPts.exists_isStraightTrivialUnion`).
Stacks: the half-size copies of the rectangles of two straight links meet end to end along the
axis of the cylinder (`Skein.RelKauffmanCylinder.exists_isJoined_stackPiece`); rectangles joined
end to end are closed bands and longer rectangles (`Skein.EndGluing.IsJoined.exists_glued`),
which a change of their speed makes straight again
(`Skein.RelKauffmanCylinder.exists_isStraight_of_speed`); so the stack of two families of
straight links is a family of straight links
(`Skein.RelKauffmanCylinder.exists_isRelFamily_stack`).  Hence the stack of two straight links
is a straight link (`Skein.RelKauffmanCylinder.isStraightLink_stackSet`), stacking carries
families of straight links to isotopies
(`Skein.RelKauffmanCylinder.relBandIsotopic_stackSet_left`,
`Skein.RelKauffmanCylinder.relBandIsotopic_stackSet_right`), and relations between straight
links to relations (`Skein.RelKauffmanCylinder.isRelKauffmanQuadruple_stackSet_left`,
`Skein.RelKauffmanCylinder.isRelKauffmanQuadruple_stackSet_right`,
`Skein.RelKauffmanCylinder.isRelFramingTwist_stackSet_left`,
`Skein.RelKauffmanCylinder.isRelFramingTwist_stackSet_right`,
`Skein.RelKauffmanCylinder.isRelTrivialUnion_stackSet_left`,
`Skein.RelKauffmanCylinder.isRelTrivialUnion_stackSet_right`).
The product: the class of the stack of straight representatives is therefore a function of two
isotopy classes (`Skein.RelKauffmanCylinder.exists_stackClass`) which satisfies the relations of
the module in each variable, and the universal property of the module
(`Skein.Directed.RelKauffmanSkeinModule.existsUnique_linearMap_mkQ`), used in each variable,
makes it a bilinear map (`Skein.RelKauffmanCylinder.exists_bilinear_stackClass`).  The two ways of
stacking three straight links differ by a change of the levels `y`, which is an isotopy
(`Skein.RelKauffmanCylinder.relBandIsotopic_stackSet_assoc`), and so do a straight link and its
stacks with the straight bands over the framed points, which form a straight link
(`Skein.RelKauffmanCylinder.isStraightLink_straightSet`,
`Skein.RelKauffmanCylinder.relBandIsotopic_stackSet_straightSet_left`,
`Skein.RelKauffmanCylinder.relBandIsotopic_stackSet_straightSet_right`); so the product is
associative and the class of the straight bands is its unit
(`Skein.RelKauffmanCylinder.exists_stackingProduct`).  The two halves of a stack meet the middle
plane in the same points (`Skein.RelKauffmanCylinder.IsStackPts.stackUp_image_inter_eq`), so
the stack of two straight links is a stacking in the sense of the statement
(`Skein.RelKauffmanCylinder.isStacking_of_isStraightLink`); straight links are transverse to the
boundary (`Skein.IsStraightLink.isDirectedRelLink`).  Finally an associative bilinear
product with a two-sided unit is the multiplication of an algebra on the module
(`LinearMap.exists_algebra_of_assoc_of_unit`): this gives the algebra and the linear isomorphism
of the statement.
Departures: the cube is the cylinder
seen along the first coordinate axis, with the framed points on the two lines `x = 0`,
`y = ± 1`, and the two halves of a stack are the half-size copies of the cylinder in `y ≥ 0` and
in `y ≤ 0`; the algebra is a ring with an algebra structure and a linear isomorphism of the
module onto it, the module keeping its own structure; the product is constructed, and the
spanning proved, for every commutative ring and all units `a`, `x`, and the two hypotheses which
fix `a` and `x` in the ring of Laurent polynomials are used for the determinant only. -/
theorem relKauffmanSkeinModule_cylinder_algebra_proved
    (o : Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))
    (a x : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ)
    (ha : (a : LaurentPolynomial (LaurentPolynomial ℤ)) =
      LaurentPolynomial.C (LaurentPolynomial.T 1))
    (hx : (x : LaurentPolynomial (LaurentPolynomial ℤ)) = LaurentPolynomial.T 1)
    (N : Set (EuclideanSpace ℝ (Fin 3)))
    (hN : N = {p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1})
    (n : ℕ) (ξ : Fin (2 * n) → ℝ → EuclideanSpace ℝ (Fin 3))
    (hξ : IsFramedPoints 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N ξ)
    (hside : ∀ i, ∀ t ∈ Set.Icc (-1 : ℝ) 1, ξ i t 0 ^ 2 + ξ i t 1 ^ 2 = 1) :
    (∀ (L L' : Set (EuclideanSpace ℝ (Fin 3)))
        (h : IsDirectedRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N ξ L)
        (h' : IsDirectedRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N ξ L'),
      IsRelTrivialUnion o N ξ L L' →
      RelKauffmanSkeinModule.mk o N ξ (LaurentPolynomial (LaurentPolynomial ℤ)) a x
          (directed := True) ⟨L', h'.isRelLink, fun _ => h'⟩ =
        ((a + a⁻¹ : LaurentPolynomial (LaurentPolynomial ℤ)) * x⁻¹ - 1) •
          RelKauffmanSkeinModule.mk o N ξ _ a x ⟨L, h.isRelLink, fun _ => h⟩) ∧
    Nonempty (Module.Basis (Fin (Nat.doubleFactorial (2 * n - 1)))
      (LaurentPolynomial (LaurentPolynomial ℤ))
      (RelKauffmanSkeinModule o N ξ (LaurentPolynomial (LaurentPolynomial ℤ)) a x
        (directed := True))) ∧
    ((∀ i, ∀ t ∈ Set.Icc (-1 : ℝ) 1, ξ i t 0 = 0 ∧ 0 < ξ i t 2 ∧ ξ i t 2 < 1) →
      (∀ i, ∃ i', ∀ t ∈ Set.Icc (-1 : ℝ) 1, ξ i' t = !₂[0, -ξ i (-t) 1, ξ i (-t) 2]) →
      ∃ (A : Type) (_ : Ring A) (_ : Algebra (LaurentPolynomial (LaurentPolynomial ℤ)) A)
        (e : RelKauffmanSkeinModule o N ξ (LaurentPolynomial (LaurentPolynomial ℤ)) a x
            (directed := True) ≃ₗ[LaurentPolynomial (LaurentPolynomial ℤ)] A),
        (∀ (L₁ L₂ L : Set (EuclideanSpace ℝ (Fin 3)))
            (h₁ : IsDirectedRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N ξ L₁)
            (h₂ : IsDirectedRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N ξ L₂)
            (h : IsDirectedRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N ξ L),
          IsStacking ξ ξ L₁ L₂ L →
          e (RelKauffmanSkeinModule.mk o N ξ _ a x ⟨L₁, h₁.isRelLink, fun _ => h₁⟩) *
              e (RelKauffmanSkeinModule.mk o N ξ _ a x ⟨L₂, h₂.isRelLink, fun _ => h₂⟩) =
            e (RelKauffmanSkeinModule.mk o N ξ _ a x ⟨L, h.isRelLink, fun _ => h⟩)) ∧
        ∀ L₁ L₂ : Set (EuclideanSpace ℝ (Fin 3)),
          IsDirectedRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N ξ L₁ →
          IsDirectedRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N ξ L₂ →
          ∃ L₁' L₂' L : Set (EuclideanSpace ℝ (Fin 3)),
            IsDirectedRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N ξ L₁' ∧
            IsDirectedRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N ξ L₂' ∧
            IsDirectedRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N ξ L ∧
            (∃ h h', RelIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N ξ ⟨L₁, h⟩ ⟨L₁', h'⟩) ∧
            (∃ h h', RelIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N ξ ⟨L₂, h⟩ ⟨L₂', h'⟩) ∧
            IsStacking ξ ξ L₁' L₂' L) := by
  subst hN
  have hmade : IsMadeTransverse o RelKauffmanCylinder.cyl ξ :=
    (FurtherNotions.TransverseEnds.isPushable_of_convex RelKauffmanCylinder.convex_cyl
      ⟨_, RelKauffmanCylinder.ctr_mem_interior_cyl⟩).isMadeTransverse hξ
        (fun i t ht => RelKauffmanCylinder.regionBoundary_cyl_subset (hξ.2.2.2 i t ht)) o
  obtain ⟨e₁, he₁⟩ := hmade.exists_linearEquiv (LaurentPolynomial (LaurentPolynomial ℤ)) a x
  have hbot := Directed.RelKauffmanSkeinModule.trivialComponentRelations_eq_bot_cylinder o ξ
    (LaurentPolynomial (LaurentPolynomial ℤ)) a x
  let e₀ := e₁.trans (Submodule.quotEquivOfEqBot _ hbot).symm
  have he₀ : ∀ L (h : IsDirectedRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) _ ξ L),
      e₀ (RelKauffmanSkeinModule.mk o _ ξ _ a x ⟨L, h.1, fun _ => h⟩) =
        Directed.ReducedRelKauffmanSkeinModule.mk o _ ξ _ a x ⟨L, h.2⟩ := fun L h =>
    congrArg Submodule.Quotient.mk (he₁ ⟨L, h.1, fun _ => h⟩)
  refine ⟨fun L L' h h' hu => e₁.injective ?_,
    (RelKauffmanCylinder.nonempty_basis o a x ha hx n ξ hξ hside).map fun B => B.map e₀.symm,
    fun hline hmirror => ?_⟩
  · rw [map_smul, he₁, he₁]
    exact sub_eq_zero.1 ((Submodule.mem_bot _).1 (hbot.le (Submodule.subset_span
      ⟨⟨L, h.2⟩, ⟨L', h'.2⟩,
        IsMadeTransverse.trivialUnion (L := ⟨L, h⟩) (L' := ⟨L', h'⟩) hu, rfl⟩)))
  have hpts := RelKauffmanCylinder.isStackPts_of_mirror hξ hside hline hmirror
  obtain ⟨μ, hprod, hassoc, hunit, hstack⟩ :=
    RelKauffmanCylinder.exists_stackingProduct_of_isStackPts o a x hpts
  obtain ⟨A, ring, algebra, e, he⟩ := μ.exists_algebra_of_assoc_of_unit hassoc hunit
  refine ⟨A, ring, algebra, e₀.trans e, fun L₁ L₂ L h₁ h₂ h hL => ?_, fun L₁ L₂ h₁ h₂ => ?_⟩
  · have hmul := (he _ _).symm.trans (congrArg e (hprod L₁ L₂ L h₁.2 h₂.2 h.2 hL))
    exact (congrArg₂ (fun u v => e u * e v) (he₀ L₁ h₁) (he₀ L₂ h₂)).trans
      (hmul.trans (congrArg e (he₀ L h).symm))
  · obtain ⟨L₁', L₂', L, g₁, g₂, i₁, i₂, -, hL⟩ := hstack L₁ L₂ h₁.2 h₂.2
    have ⟨_, _, _, _, _, _, ⟨d₁, hd₁, s₁⟩, ⟨d₂, hd₂, s₂⟩, _, hset⟩ := hL
    obtain ⟨d, hd, s⟩ := RelKauffmanCylinder.isStraightLink_stackSet hpts s₁ s₂ hd₁ hd₂
    have h₁' := s₁.isDirectedRelLink hd₁
    have h₂' := s₂.isDirectedRelLink hd₂
    have hiso := hmade.isotopic_iff
    exact ⟨L₁', L₂', L, h₁', h₂', hset ▸ s.isDirectedRelLink hd,
      ⟨h₁.1, h₁'.1, (hiso ⟨L₁, h₁⟩ ⟨L₁', h₁'⟩).2 i₁⟩,
      ⟨h₂.1, h₂'.1, (hiso ⟨L₂, h₂⟩ ⟨L₂', h₂'⟩).2 i₂⟩, hL⟩

end Skein
