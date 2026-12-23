import Canon.Lemmas.ComplementaryLemmas.RelativeCharacterVariety.Points
import Mathlib.CategoryTheory.Groupoid.Subgroupoid

/-!
# Discrete models of relative character varieties

A finite presentation of the fundamental groupoid of a marked surface on finitely many points gives
an affine variety with an action of a finite product of copies of `SL₂`, and the relative character
variety of the surface maps to the algebraic quotient.

## Main definitions

* `ComplementaryLemmas.SurfacePresentation S`: finite presentations of the fundamental groupoid;
* `ComplementaryLemmas.SurfacePresentation.RepresentationRing`: functions on the discrete representation
  space;
* `ComplementaryLemmas.SurfacePresentation.characterRing`: functions on the discrete character variety;
* `ArcMarkedSurface.GroupoidGenerators.comparisonMap`: the map from the relative character variety
  to the discrete one.
-/

noncomputable section

universe u v

open Set CategoryTheory MvPolynomial Matrix.SpecialLinearGroup
open scoped MatrixGroups TensorProduct

namespace ComplementaryLemmas

open RelativeCharacter

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type u} [TopologicalSpace F] [ChartedSpace H F]

/-- The oriented graph with vertices `V` whose edges are given homotopy classes `G` of paths between
points of `V`. -/
def PathQuiver (V : Finset F)
    (_G : ∀ v w : V, Finset ((⟨v⟩ : FundamentalGroupoid F) ⟶ ⟨w⟩)) : Type u :=
  V

instance (V : Finset F) (G : ∀ v w : V, Finset ((⟨v⟩ : FundamentalGroupoid F) ⟶ ⟨w⟩)) :
    Quiver (PathQuiver V G) :=
  ⟨fun v w => G v w⟩

/-- The product in the fundamental groupoid of a word in the paths `G` and their inverses. -/
def pathFunctor (V : Finset F) (G : ∀ v w : V, Finset ((⟨v⟩ : FundamentalGroupoid F) ⟶ ⟨w⟩)) :
    Quiver.FreeGroupoid (PathQuiver V G) ⥤ FundamentalGroupoid F :=
  Quiver.FreeGroupoid.lift
    { obj := fun v : PathQuiver V G => ⟨Subtype.val v⟩
      map := fun β => Subtype.val β }

/-- A *finite presentation* `P = (V, G, RL)` of the fundamental groupoid `Π₁(Σ, V)` of a marked
surface `Σ` on a finite set `V` of its points.

See more: korinman-stated-skein-survey p.32; korinman-stated-skein-survey p.14 -/
structure SurfacePresentation (S : ArcMarkedSurface 𝓝 F) where
  /-- The objects of the groupoid. -/
  V : Finset F
  /-- `V` has one point on each boundary arc. -/
  existsUnique_mem_edge (a : S.Edge) : ∃! v, v ∈ V ∧ v ∈ range (S.edge a)
  /-- `V` has a point on each component of the surface. -/
  exists_joined (x : F) : ∃ v ∈ V, Joined v x
  /-- The generators: homotopy classes of paths between points of `V`. -/
  G (v w : V) : Finset ((⟨v⟩ : FundamentalGroupoid F) ⟶ ⟨w⟩)
  /-- Every path between points of `V` is a product of generators and their inverses. -/
  full : (pathFunctor V G).Full
  /-- The relations: words in the generators and their inverses. -/
  RL (v w : Quiver.FreeGroupoid (PathQuiver V G)) : Finset (v ⟶ w)
  /-- A word is a trivial path if and only if it is a product of conjugates of relations and their
  inverses. -/
  ker_eq : Subgroupoid.ker (pathFunctor V G) = Subgroupoid.generatedNormal fun v w => RL v w

namespace SurfacePresentation

variable {S : ArcMarkedSurface 𝓝 F} (P : SurfacePresentation S)

/-- The generators of a presentation. -/
abbrev Generator : Type u := Σ v w : P.V, P.G v w

/-- The groupoid of words in the generators and their inverses. -/
abbrev Word : Type u := Quiver.FreeGroupoid (PathQuiver P.V P.G)

section Group

variable {M N : Type*} [Group M] [Group N]

/-- The value in a group of a word, for given values of the generators. -/
def wordFunctor (ρ : P.Generator → M) : P.Word ⥤ SingleObj M :=
  Quiver.FreeGroupoid.lift (V' := SingleObj M)
    { obj := fun _ => SingleObj.star _
      map := fun {v w} β => (ρ ⟨v, w, β⟩ : M) }

theorem groupValue_wordFunctor {ρ : P.Generator → M} (Φ : P.Word ⥤ SingleObj M)
    (h : ∀ {v w : PathQuiver P.V P.G} (β : v ⟶ w),
      groupValue Φ ((Quiver.FreeGroupoid.of _).map β) = ρ ⟨v, w, β⟩) {v w : P.Word} (R : v ⟶ w) :
    groupValue (P.wordFunctor ρ) R = groupValue Φ R := by
  have hΦ : Φ = P.wordFunctor ρ :=
    Quiver.FreeGroupoid.lift_unique _ _ (Prefunctor.ext (fun _ => rfl) fun _ _ β => h β)
  rw [hΦ]

theorem map_groupValue_wordFunctor (f : M →* N) (ρ : P.Generator → M) {v w : P.Word} (R : v ⟶ w) :
    f (groupValue (P.wordFunctor ρ) R) = groupValue (P.wordFunctor fun β => f (ρ β)) R :=
  (P.groupValue_wordFunctor (ρ := fun β => f (ρ β)) (P.wordFunctor ρ ⋙ SingleObj.mapHom M N f)
    (fun β => congrArg f (mul_one (ρ ⟨_, _, β⟩))) R).symm

/-- The values of a representation of the fundamental groupoid satisfy the relations. -/
theorem groupValue_of_mem_RL (Φ : FundamentalGroupoid F ⥤ SingleObj M) {v w : P.Word} {R : v ⟶ w}
    (hR : R ∈ P.RL v w) : groupValue (P.wordFunctor fun β => groupValue Φ β.2.2.1) R = 1 := by
  have h : R ∈ (Subgroupoid.ker (pathFunctor P.V P.G)).arrows v w := by
    rw [P.ker_eq]
    exact (Subgroupoid.IsNormal.generatedNormal_le _
      (Subgroupoid.generatedNormal_isNormal fun v w => (P.RL v w : Set (v ⟶ w)))).1 le_rfl v w hR
  have h1 : ∀ {x y : FundamentalGroupoid F} (e : x = y), groupValue Φ (eqToHom e) = 1 := by
    rintro x _ rfl
    exact groupValue_id Φ x
  obtain ⟨e, he⟩ := (Subgroupoid.mem_ker_iff _ _).1 h
  rw [P.groupValue_wordFunctor (ρ := fun β => groupValue Φ β.2.2.1) (pathFunctor P.V P.G ⋙ Φ)
    fun β => congrArg Φ.map (Category.id_comp _)]
  exact (congrArg Φ.map he).trans (h1 e)

end Group

variable (k : Type v) [Field k]

/-- The matrix of the coordinates of the factor `β` of `SL₂^G`. -/
def freeMatrix (β : P.Generator) : SL(2, CoordinateRing P.Generator k) :=
  ⟨(Ideal.Quotient.mkₐ k (detIdeal P.Generator k)).mapMatrix (coordMatrix _ k β), by
    rw [← AlgHom.map_det, ← map_one (Ideal.Quotient.mkₐ k (detIdeal P.Generator k))]
    exact Ideal.Quotient.eq.2 (Ideal.subset_span ⟨β, rfl⟩)⟩

/-- The equations `R(ρ) = 1₂` on `SL₂^G`, for the relations `R`. -/
def relationIdeal : Ideal (CoordinateRing P.Generator k) :=
  Ideal.span {x | ∃ v w, ∃ R ∈ P.RL v w, ∃ i j,
    x = ((groupValue (P.wordFunctor (P.freeMatrix k)) R).1 - 1) i j}

/-- The algebra of functions on the *discrete representation space* `R_SL₂(Σ, P)`, the subspace of
`SL₂^G` on which the relations hold.

See more: korinman-stated-skein-survey p.33; korinman-stated-skein-survey p.32
Convention: `k` is any field; the source takes the complex numbers. -/
abbrev RepresentationRing : Type (max u v) := CoordinateRing P.Generator k ⧸ P.relationIdeal k

/-- The matrix `M(β)` of the functions `ρ ↦ ρ(β)_{ij}` on the discrete representation space. -/
def matrix (β : P.Generator) : SL(2, P.RepresentationRing k) :=
  Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk (P.relationIdeal k)) (P.freeMatrix k β)

section Points

variable {T : Type*} [CommRing T] [Algebra k T] (ρ : P.Generator → SL(2, T))

/-- The point of `SL₂^G` with given matrices. -/
def freePoint : CoordinateRing P.Generator k →ₐ[k] T :=
  Ideal.Quotient.liftₐ _ (aeval fun x => ρ x.1 x.2.1 x.2.2) <| by
    suffices h : detIdeal P.Generator k ≤
        RingHom.ker (aeval fun x : P.Generator × Fin 2 × Fin 2 => ρ x.1 x.2.1 x.2.2) from
      fun r hr => h hr
    rw [detIdeal, Ideal.span_le]
    rintro _ ⟨β, rfl⟩
    have h : (aeval fun x : P.Generator × Fin 2 × Fin 2 => ρ x.1 x.2.1 x.2.2 :
        _ →ₐ[k] T).mapMatrix (coordMatrix _ k β) = ρ β := by
      ext i j
      exact aeval_X _ _
    rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_one, AlgHom.map_det, h, (ρ β).det_coe,
      sub_self]

theorem map_freePoint (β : P.Generator) :
    Matrix.SpecialLinearGroup.map (P.freePoint k ρ).toRingHom (P.freeMatrix k β) = ρ β := by
  ext i j
  exact aeval_X _ _

/-- The point of the discrete representation space with given matrices. -/
def ofMatrices (hρ : ∀ v w, ∀ R ∈ P.RL v w, groupValue (P.wordFunctor ρ) R = 1) :
    P.RepresentationRing k →ₐ[k] T :=
  Ideal.Quotient.liftₐ _ (P.freePoint k ρ) <| by
    suffices h : P.relationIdeal k ≤ RingHom.ker (P.freePoint k ρ) from fun r hr => h hr
    rw [relationIdeal, Ideal.span_le]
    rintro _ ⟨v, w, R, hR, i, j, rfl⟩
    have h := P.map_groupValue_wordFunctor
      (Matrix.SpecialLinearGroup.map (P.freePoint k ρ).toRingHom) (P.freeMatrix k) R
    simp only [map_freePoint, hρ v w R hR] at h
    rw [SetLike.mem_coe, RingHom.mem_ker, Matrix.sub_apply, map_sub, sub_eq_zero]
    refine (congrFun (congrFun (congrArg Subtype.val h) i) j).trans ?_
    rw [Matrix.one_apply, Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply]
    split_ifs
    exacts [(map_one _).symm, (map_zero _).symm]

end Points

/-- The restriction `Res : R_SL₂(Σ) → R_SL₂(Σ, P)` of representations to the generators, on
functions. -/
def restriction : P.RepresentationRing k →ₐ[k] S.RepresentationCoordinateRing k :=
  P.ofMatrices k (fun β => groupValue (pointRepresentation
    (AlgHom.id k (S.RepresentationCoordinateRing k))) β.2.2.1) fun _ _ _ hR =>
      P.groupValue_of_mem_RL _ hR

/-- The algebra of functions on the *discrete character variety*
`X_SL₂(Σ, P) = R_SL₂(Σ, P) // G_V`, the functions on the discrete representation space that are
invariant under the discrete gauge group.  The points `g` of this group with values in a `k`-algebra
`T` are the maps `V → SL₂(T)` that are trivial on the boundary arcs, and `g` takes the point `φ` of
the discrete representation space to `φ'` if `φ'(M(β)) = g(t(β)) φ(M(β)) g(s(β))⁻¹` for all
generators `β`.

See more: korinman-stated-skein-survey p.33
Convention: `k` is any field; the source takes the complex numbers. -/
def characterRing : Subalgebra k (P.RepresentationRing k) where
  carrier := {f | ∀ (T : Type (max u v)) [CommRing T] [Algebra k T]
    (φ φ' : P.RepresentationRing k →ₐ[k] T) (g : P.V → SL(2, T)),
      (∀ v : P.V, v.1 ∈ ⋃ a, range (S.edge a) → g v = 1) →
      (∀ β : P.Generator, Matrix.SpecialLinearGroup.map φ'.toRingHom (P.matrix k β) =
        g β.2.1 * Matrix.SpecialLinearGroup.map φ.toRingHom (P.matrix k β) * (g β.1)⁻¹) →
      φ' f = φ f}
  algebraMap_mem' c T _ _ φ φ' _ _ _ := by rw [AlgHom.commutes, AlgHom.commutes]
  add_mem' hf hg T _ _ φ φ' g h₁ h₂ := by
    rw [map_add, map_add, hf T φ φ' g h₁ h₂, hg T φ φ' g h₁ h₂]
  mul_mem' hf hg T _ _ φ φ' g h₁ h₂ := by
    rw [map_mul, map_mul, hf T φ φ' g h₁ h₂, hg T φ φ' g h₁ h₂]

variable {k} in
theorem map_restriction {T : Type*} [CommRing T] [Algebra k T]
    (φ : S.RepresentationCoordinateRing k →ₐ[k] T) (β : P.Generator) :
    Matrix.SpecialLinearGroup.map (φ.comp (P.restriction k)).toRingHom (P.matrix k β) =
      pointMatrix φ β.2.2.1 := by
  ext i j
  exact congrArg φ (aeval_X _ _)

/-- The restriction of an invariant function on the discrete representation space is invariant under
the gauge group of the surface. -/
theorem restriction_mem {f : P.RepresentationRing k} (hf : f ∈ P.characterRing k) :
    P.restriction k f ∈ characterCoordinateRing k S := by
  refine hf (S.GaugeCoordinateRing k ⊗[k] S.RepresentationCoordinateRing k)
    (Algebra.TensorProduct.includeRight.comp (P.restriction k))
    ((S.representationCoaction k).comp (P.restriction k))
    (fun v => gaugeMatrix Algebra.TensorProduct.includeLeft v.1) (fun v hv => ?_) fun β => ?_
  · obtain ⟨a, t, ht⟩ := mem_iUnion.1 hv
    rw [← ht, gaugeMatrix_edge]
  · rw [map_restriction, map_restriction]
    exact pointMatrix_representationCoaction β.2.2.1

end SurfacePresentation

/-- The *comparison map* `Ψ_P : X_SL₂(Σ) → X_SL₂(Σ, P)` from the relative character variety of a
marked surface to its discrete model for a finite presentation `P`, which restricts representations
to the generators.

See more: korinman-stated-skein-survey p.33
Convention: on points with values in `k`, which is any field; the source takes the complex numbers. -/
def _root_.ArcMarkedSurface.GroupoidGenerators.comparisonMap {S : ArcMarkedSurface 𝓝 F}
    {k : Type v} [Field k] (P : SurfacePresentation S) (x : S.GaugeQuotient k) :
    P.characterRing k →ₐ[k] k :=
  x.comp (((P.restriction k).comp (P.characterRing k).val).codRestrict _ fun f =>
    P.restriction_mem k f.2)

end ComplementaryLemmas

end
