/-
Tests for composites and inverses of piecewise linear homeomorphisms.
-/
import Canon.Published3.PiecewiseLinear.Homeomorphism
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Basic.Sanity

/-!
# Tests for composites and inverses of piecewise linear homeomorphisms

The laws of a groupoid hold.  A map onto the standard segment from a path with two edges has an
inverse that is not affine, and its composite with the reflection exchanges the ends.
-/

namespace Published3

namespace PLHomeomorphismSanity

open Geometry Geometry.SimplicialComplex

variable {E F G H : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G] [AddCommGroup H] [Module ℝ H]
  {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F} {M : SimplicialComplex ℝ G}
  {N : SimplicialComplex ℝ H}

/-- The composite applies the first map and then the second. -/
theorem plComp_apply (e : PLEquiv K L) (f : PLEquiv L M) (x : K.space) :
    (plComp e f).toEquiv x = f.toEquiv (e.toEquiv x) :=
  rfl

/-- The inverse undoes the map. -/
theorem plInverse_apply (e : PLEquiv K L) (x : K.space) :
    (plInverse e).toEquiv (e.toEquiv x) = x :=
  e.toEquiv.symm_apply_apply x

/-- The map undoes its inverse. -/
theorem apply_plInverse (e : PLEquiv K L) (y : L.space) :
    e.toEquiv ((plInverse e).toEquiv y) = y :=
  e.toEquiv.apply_symm_apply y

/-- Composition is associative. -/
theorem plComp_assoc (e : PLEquiv K L) (f : PLEquiv L M) (g : PLEquiv M N) :
    plComp (plComp e f) g = plComp e (plComp f g) :=
  rfl

/-- The inverse of a composite is the composite of the inverses in the other order. -/
theorem plInverse_plComp (e : PLEquiv K L) (f : PLEquiv L M) :
    plInverse (plComp e f) = plComp (plInverse f) (plInverse e) :=
  rfl

/-- The composite of a piecewise linear homeomorphism with its inverse is the identity. -/
theorem plComp_plInverse (e : PLEquiv K L) :
    (plComp e (plInverse e)).toEquiv = Equiv.refl K.space ∧
      (plComp (plInverse e) e).toEquiv = Equiv.refl L.space :=
  ⟨Equiv.self_trans_symm e.toEquiv, Equiv.symm_trans_self e.toEquiv⟩

/-- The inverse of the inverse is the given map. -/
theorem plInverse_plInverse (e : PLEquiv K L) : plInverse (plInverse e) = e :=
  rfl

/-- A piecewise linear homeomorphism can be cancelled: different maps have different composites with
it. -/
theorem toEquiv_eq_of_plComp_eq {e : PLEquiv K L} {f g : PLEquiv L M}
    (h : plComp e f = plComp e g) : f.toEquiv = g.toEquiv := by
  refine Equiv.ext fun y => ?_
  obtain ⟨x, rfl⟩ := e.toEquiv.surjective y
  exact congrArg (fun k : PLEquiv K M => k.toEquiv x) h

/-- A path with two edges is carried onto the standard segment by a map that sends its middle vertex
to the midpoint. The inverse sends the midpoint to the middle vertex and each end to an end, so it
is not affine. -/
theorem exists_plInverse_path :
    ∃ e : PLEquiv (onFinsupp (𝕜 := ℝ) twoEdges) (stdSimplex 1), ∀ y : (stdSimplex 1).space,
      (((plInverse e).toEquiv y : (onFinsupp (𝕜 := ℝ) twoEdges).space) : Fin 3 →₀ ℝ) 1 =
        1 - |(y : Fin 2 →₀ ℝ) 0 - (y : Fin 2 →₀ ℝ) 1| := by
  obtain ⟨e, he⟩ := BasicSanity.exists_plEquiv_twoEdges_stdSimplex_one
  refine ⟨e, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := e.toEquiv.surjective y
  have h0 : (e.toEquiv x : Fin 2 →₀ ℝ) = foldTwoEdges x := he x
  obtain ⟨h1, h2, h3⟩ := (mem_space_onFinsupp_twoEdges (x : Fin 3 →₀ ℝ)).1 x.2
  rw [plInverse_apply, h0, foldTwoEdges_apply_zero, foldTwoEdges_apply_one]
  rcases h3 with h3 | h3
  · rw [abs_of_nonneg (by linarith [h1 0])]
    linarith
  · rw [abs_of_nonpos (by linarith [h1 2])]
    linarith

/-- The reflection of the standard segment after the map onto it from a path with two edges: the
first vertex of the path goes to the second end of the segment, and the last one to the first. -/
theorem exists_plComp_reflection :
    ∃ (e : PLEquiv (onFinsupp (𝕜 := ℝ) twoEdges) (stdSimplex 1))
      (r : PLEquiv (stdSimplex 1) (stdSimplex 1)), ∀ x : (onFinsupp (𝕜 := ℝ) twoEdges).space,
      ((plComp e r).toEquiv x : Fin 2 →₀ ℝ) 0 =
        (x : Fin 3 →₀ ℝ) 1 / 2 + (x : Fin 3 →₀ ℝ) 2 := by
  obtain ⟨e, he⟩ := BasicSanity.exists_plEquiv_twoEdges_stdSimplex_one
  have hf := (BasicSanity.finite_faces_stdSimplex_and_boundary 1).1
  have htop : (⊤ : PreAbstractSimplicialComplex (Fin 2)).map (Equiv.swap 0 1) = ⊤ := by
    refine PreAbstractSimplicialComplex.ext (Set.ext fun t => ⟨?_, fun ht => ?_⟩)
    · rintro ⟨s, hs, rfl⟩
      exact Finset.Nonempty.image hs _
    · refine ⟨t.image (Equiv.swap 0 1), Finset.Nonempty.image ht _, ?_⟩
      have : (Equiv.swap (0 : Fin 2) 1 : Fin 2 → Fin 2) ∘ Equiv.swap 0 1 = id :=
        funext fun i => Equiv.swap_apply_self 0 1 i
      exact Finset.image_image.trans (by rw [this, Finset.image_id])
  obtain ⟨r, hr⟩ := BasicSanity.exists_plEquiv_of_linearMap hf hf
    (Finsupp.lmapDomain ℝ ℝ (Equiv.swap (0 : Fin 2) 1))
    (Finsupp.mapDomain_injective (Equiv.swap (0 : Fin 2) 1).injective).injOn
    ((image_lmapDomain_space_onFinsupp _ _).trans
      (congrArg (fun P => (onFinsupp (𝕜 := ℝ) P).space) htop))
  refine ⟨e, r, fun x => ?_⟩
  have h1 : ((plComp e r).toEquiv x : Fin 2 →₀ ℝ) =
      Finsupp.lmapDomain ℝ ℝ (Equiv.swap (0 : Fin 2) 1) (e.toEquiv x : Fin 2 →₀ ℝ) := hr _
  have h2 : (e.toEquiv x : Fin 2 →₀ ℝ) = foldTwoEdges x := he x
  have h3 (y : Fin 2 →₀ ℝ) : Finsupp.lmapDomain ℝ ℝ (Equiv.swap (0 : Fin 2) 1) y 0 = y 1 :=
    Finsupp.mapDomain_apply (Equiv.swap (0 : Fin 2) 1).injective y 1
  rw [h1, h3, h2, foldTwoEdges_apply_one]

end PLHomeomorphismSanity

end Published3
