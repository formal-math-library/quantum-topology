/-
Tests for the homomorphism of skein algebras induced by an inclusion of marked surfaces.
-/
import Canon.Skein.MullerFunctoriality
import Canon.Lemmas.Skein.MarkedHalfPlane
import Canon.Lemmas.Skein.MullerEnds
import Canon.Lemmas.Skein.MullerRestrict
import Canon.Lemmas.Manifold.HalfSpaceCurve
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.OrientationPreserves
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.ZMod.Basic

/-!
# Tests for `Skein.MullerSkein.map`

* Inclusions of marked surfaces: the identity; the identity of a surface of which more points are
  marked, the example of the source; composites; the inclusion of an open piece with the marked
  points that it contains; the closed half-space in the Euclidean space, a piece whose boundary
  goes to the interior; orientation-preserving diffeomorphisms.  Non-examples: an
  orientation-reversing map, a constant map, a map that sends a marked point to a point that is
  not marked.
* The image of a tangle: its bands and ends are the images of the bands and ends, it is
  determined by its bands, and it is compatible with the empty tangle, stacks, the identity and
  composites.
* Values: the induced homomorphism sends the class of a tangle to the class of its image, the
  unit to the unit and a stack to the product of the classes of the images; it is the only linear
  map with these values on the classes of tangles, and it does not depend on the proof that the
  map is an inclusion of marked surfaces.  Over the Laurent polynomials in an eighth root of `q`
  it is the homomorphism of the source.
* Functoriality: the identity induces the identity, composites induce composites, and an
  orientation-preserving diffeomorphism induces a bijection whose inverse is induced by the
  inverse diffeomorphism.
* The example of the source: when more points of a surface are marked, the induced homomorphism
  sends the class of a tangle to the class of the same tangle, and it is injective, with an
  explicit linear left inverse.  Without marked points in the source, a class of a tangle with
  ends that is not zero is not in the image; in the half-plane with two marked points the
  homomorphism is injective and not surjective.
* The induced homomorphism is not zero: over a nontrivial ring with `q + q⁻¹ = 1` the image of
  the unit is not zero.
-/

namespace Skein.MullerFunctorialitySanity

open scoped Manifold ContDiff
open Set Function Module

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
  {S'' : Type*} [TopologicalSpace S''] [ChartedSpace H'' S''] [IsManifold I'' ∞ S'']
  {o : Manifold.Orientation I S} {o' : Manifold.Orientation I' S'}
  {o'' : Manifold.Orientation I'' S''} {P : Set S} {P' : Set S'} {P'' : Set S''}
  {j : S → S'} {R : Type*} [CommRing R] {q : Rˣ}

/-! ### Inclusions of marked surfaces -/

omit [FiniteDimensional ℝ E] in
/-- The identity of a marked surface is an inclusion of marked surfaces. -/
theorem isMarkedInclusion_id (o : Manifold.Orientation I S) (P : Set S) :
    IsMarkedInclusion o o P P id :=
  ⟨contMDiff_id, injective_id, fun x => o.preservesAt_id x, fun _ h => h, fun _ _ h => h,
    fun _ _ _ _ h => h⟩

omit [FiniteDimensional ℝ E] in
/-- The example of the source: the identity of a surface is an inclusion of marked surfaces when
more points are marked in the target, the marked points of the target being isolated from each
other. -/
theorem isMarkedInclusion_id_of_subset (o : Manifold.Orientation I S) {P Q : Set S}
    (hPQ : P ⊆ Q) (hQ : ∀ x ∈ Q, connectedComponentIn Q x = {x}) :
    IsMarkedInclusion o o P Q id := by
  refine ⟨contMDiff_id, injective_id, fun x => o.preservesAt_id x, fun x hx => hPQ hx,
    fun _ _ h => h, fun x hx y hy h => ?_⟩
  rw [id, id, hQ x (hPQ hx), hQ y (hPQ hy)] at h
  rw [singleton_eq_singleton_iff.1 h]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [FiniteDimensional ℝ E''] in
/-- The composite of two inclusions of marked surfaces is an inclusion of marked surfaces. -/
theorem isMarkedInclusion_comp {k : S' → S''} (hk : IsMarkedInclusion o' o'' P' P'' k)
    (hj : IsMarkedInclusion o o' P P' j) : IsMarkedInclusion o o'' P P'' (k ∘ j) :=
  ⟨hk.contMDiff.comp hj.contMDiff, hk.injective.comp hj.injective,
    fun x => (hk.preserves (j x)).comp (hj.preserves x)
      (hk.contMDiff.mdifferentiableAt (by simp)) (hj.contMDiff.mdifferentiableAt (by simp)),
    fun x hx => hk.mapsTo _ (hj.mapsTo x hx),
    fun x hx hxb => hk.boundary _ (hj.mapsTo x hx) (hj.boundary x hx hxb),
    fun x hx y hy h => hj.component x hx y hy
      (hk.component _ (hj.mapsTo x hx) _ (hj.mapsTo y hy) h)⟩

omit [FiniteDimensional ℝ E] in
/-- The inclusion of an open piece `U` of an oriented surface, with the restricted orientation
and with the marked points that lie in `U`, is an inclusion of marked surfaces, the marked
points being isolated from each other. -/
theorem isMarkedInclusion_subtype_val (o : Manifold.Orientation I S)
    (U : TopologicalSpace.Opens S) {Q : Set S} (hQ : ∀ x ∈ Q, connectedComponentIn Q x = {x}) :
    IsMarkedInclusion (o.restrictOpens U) o (Subtype.val ⁻¹' Q) Q Subtype.val := by
  refine ⟨contMDiff_subtype_val, Subtype.val_injective, o.restrictOpens_preserves U,
    fun x hx => hx, fun x _ hxb => hxb, fun x hx y hy h => ?_⟩
  rw [hQ _ hx, hQ _ hy] at h
  rw [Subtype.ext (singleton_eq_singleton_iff.1 h)]

/-- A piece whose boundary goes to the interior: the closed half-space of dimension `n`, a
surface with boundary for `n = 2`, sits in the Euclidean space of dimension `n`, which has no
boundary.  With constant orientations given by the same orientation of the model vector space
and without marked points, this is an inclusion of marked surfaces. -/
theorem isMarkedInclusion_halfSpace_val (n : ℕ) [NeZero n]
    (w : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))))) :
    IsMarkedInclusion (Manifold.Orientation.ofModel (𝓡∂ n) w)
      (Manifold.Orientation.ofModel (𝓡 n) w) (∅ : Set (EuclideanHalfSpace n))
      (∅ : Set (EuclideanSpace ℝ (Fin n))) Subtype.val := by
  have hval : ∀ x : EuclideanHalfSpace n,
      (Subtype.val : EuclideanHalfSpace n → EuclideanSpace ℝ (Fin n)) = extChartAt (𝓡∂ n) x := by
    intro x
    rw [extChartAt_coe, chartAt_self_eq]
    rfl
  refine ⟨?_, Subtype.val_injective, fun x => ⟨LinearEquiv.refl ℝ _, fun v => ?_, ?_⟩,
    fun _ hx => hx.elim, fun _ hx => hx.elim, fun _ hx => hx.elim⟩
  · intro x
    rw [hval x]
    exact (contMDiffOn_extChartAt (I := 𝓡∂ n) (x := x) (n := ∞)).contMDiffAt
      (chart_source_mem_nhds _ x)
  · rw [hval x, mfderiv_extChartAt_self]
    rfl
  · exact (Manifold.Orientation.reindex_finCongr_self _ _).trans
      (Manifold.Orientation.map_refl_apply w)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- An orientation-preserving diffeomorphism is an inclusion of marked surfaces onto the surface
whose marked points are the images of the marked points. -/
theorem isMarkedInclusion_diffeomorph (Φ : S ≃ₘ^∞⟮I, I'⟯ S') (ho : o.Preserves o' Φ)
    (P : Set S) : IsMarkedInclusion o o' P (Φ '' P) Φ := by
  refine ⟨Φ.contMDiff, Φ.injective, ho, fun x hx => mem_image_of_mem _ hx,
    fun x _ hxb => ?_, fun x hx y hy h => ?_⟩
  · by_contra hb
    have h1 : I'.IsInteriorPoint (Φ x) := by
      rw [← ModelWithCorners.compl_interior] at hb
      exact not_not.1 hb
    have h2 : I.IsInteriorPoint (Φ.symm (Φ x)) :=
      isInteriorPoint_of_preserves Φ.symm.contMDiff ho.diffeomorph_symm h1
    rw [Φ.symm_apply_apply] at h2
    rw [← ModelWithCorners.compl_interior] at hxb
    exact hxb h2
  · have hx' := Φ.toHomeomorph.image_connectedComponentIn hx
    have hy' := Φ.toHomeomorph.image_connectedComponentIn hy
    have h' : Φ.toHomeomorph '' connectedComponentIn P x =
        Φ.toHomeomorph '' connectedComponentIn P y := hx'.trans (h.trans hy'.symm)
    exact Φ.toHomeomorph.injective.image_injective h'

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- A non-example: an orientation-reversing map of a non-empty surface is not an inclusion of
marked surfaces; the surface that it maps to must carry the opposite orientation. -/
theorem not_isMarkedInclusion_of_reverses [Nonempty S] (ho : o.Reverses o' j) :
    ¬IsMarkedInclusion o o' P P' j := fun h =>
  (h.preserves (Classical.arbitrary S)).not_neg (ho (Classical.arbitrary S))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- A non-example: a constant map of a surface with more than one point is not an inclusion of
marked surfaces. -/
theorem not_isMarkedInclusion_const [Nontrivial S] (y₀ : S') :
    ¬IsMarkedInclusion o o' P P' (fun _ : S => y₀) := fun h => by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne S
  exact hxy (h.injective rfl)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- A non-example: a map that sends a marked point to a point that is not marked is not an
inclusion of marked surfaces. -/
theorem not_isMarkedInclusion_of_notMem {x : S} (hx : x ∈ P) (hjx : j x ∉ P') :
    ¬IsMarkedInclusion o o' P P' j := fun h => hjx (h.mapsTo x hx)

/-! ### The image of a tangle -/

/-- The bands of the image of a tangle are the images of its bands under `(x, t) ↦ (j x, t)`. -/
theorem markedTangle_image_fst (h : IsMarkedInclusion o o' P P' j) (T : MarkedTangle I P) :
    (T.image h).1.1 = Prod.map j (id : ℝ → ℝ) '' T.1.1 :=
  rfl

/-- The ends of the image of a tangle are the images of its ends. -/
theorem markedTangle_image_snd (h : IsMarkedInclusion o o' P P' j) (T : MarkedTangle I P)
    (l : Unit) : (T.image h).1.2 l = Prod.map j (id : ℝ → ℝ) '' T.1.2 l :=
  rfl

/-- The image of a tangle is the only `P'`-tangle whose bands are the images of its bands. -/
theorem eq_markedTangle_image_of_fst_eq (h : IsMarkedInclusion o o' P P' j)
    (T : MarkedTangle I P) (U : MarkedTangle I' P')
    (hU : U.1.1 = Prod.map j (id : ℝ → ℝ) '' T.1.1) : U = T.image h :=
  StatedTangle.ext_of_fst_eq hU

/-- The image of the empty tangle is the empty tangle. -/
theorem markedTangle_image_empty (h : IsMarkedInclusion o o' P P' j) :
    MarkedTangle.image h (StatedTangle.empty I P Unit) = StatedTangle.empty I' P' Unit :=
  Subtype.ext (tangleImage_empty j)

/-- The image of a stack of two tangles is the stack of their images. -/
theorem markedTangle_image_stack (h : IsMarkedInclusion o o' P P' j)
    (T₁ T₂ : MarkedTangle I P) :
    MarkedTangle.image h (T₁.stack T₂) = (T₁.image h).stack (T₂.image h) :=
  Subtype.ext (tangleImage_stack j T₁ T₂ (U₁ := T₁.image h) (U₂ := T₂.image h) rfl rfl)

/-- The image of a tangle under the identity is the tangle itself. -/
theorem markedTangle_image_id (T : MarkedTangle I P) : T.image (isMarkedInclusion_id o P) = T :=
  StatedTangle.ext_of_fst_eq (by rw [markedTangle_image_fst, Prod.map_id, Set.image_id])

/-- The image of a tangle under a composite is the image of its image. -/
theorem markedTangle_image_comp {k : S' → S''} (hk : IsMarkedInclusion o' o'' P' P'' k)
    (hj : IsMarkedInclusion o o' P P' j) (T : MarkedTangle I P) :
    T.image (isMarkedInclusion_comp hk hj) = (T.image hj).image hk :=
  StatedTangle.ext_of_fst_eq (by
    rw [markedTangle_image_fst, markedTangle_image_fst, markedTangle_image_fst,
      Set.image_image]
    rfl)

/-! ### Values of the induced homomorphism -/

/-- The value on classes: the induced homomorphism sends the class of a tangle to the class of
its image. -/
theorem map_mk (h : IsMarkedInclusion o o' P P' j) (T : MarkedTangle I P) :
    MullerSkein.map h R q (MullerSkein.mk o P R q T) = MullerSkein.mk o' P' R q (T.image h) :=
  Classical.choose_spec (MullerSkein.exists_algHom_image h R q) T

/-- The value on classes, without naming the image: the class of a `P`-tangle `T` goes to the
class of any `P'`-tangle whose bands are the images of the bands of `T`. -/
theorem map_mk_of_fst_eq (h : IsMarkedInclusion o o' P P' j) (T : MarkedTangle I P)
    (U : MarkedTangle I' P') (hU : U.1.1 = Prod.map j (id : ℝ → ℝ) '' T.1.1) :
    MullerSkein.map h R q (MullerSkein.mk o P R q T) = MullerSkein.mk o' P' R q U := by
  rw [map_mk, eq_markedTangle_image_of_fst_eq h T U hU]

/-- The class of the empty tangle, the unit of the skein algebra, goes to the class of the empty
tangle. -/
theorem map_mk_empty (h : IsMarkedInclusion o o' P P' j) :
    MullerSkein.map h R q (MullerSkein.mk o P R q (StatedTangle.empty I P Unit)) =
      MullerSkein.mk o' P' R q (StatedTangle.empty I' P' Unit) := by
  rw [map_mk, markedTangle_image_empty]

/-- The class of a stack goes to the class of the stack of the images: the induced homomorphism
respects the products, which are given by stacking. -/
theorem map_mk_stack (h : IsMarkedInclusion o o' P P' j) (T₁ T₂ : MarkedTangle I P) :
    MullerSkein.map h R q (MullerSkein.mk o P R q (T₁.stack T₂)) =
      MullerSkein.mk o' P' R q (T₁.image h) * MullerSkein.mk o' P' R q (T₂.image h) := by
  rw [map_mk, markedTangle_image_stack, MullerSkein.mk_mul_mk]

/-- Uniqueness: a linear map that sends the class of every tangle to the class of its image is
the induced homomorphism. -/
theorem eq_map_of_forall_mk (h : IsMarkedInclusion o o' P P' j)
    (φ : MullerSkein o P R q →ₗ[R] MullerSkein o' P' R q)
    (hφ : ∀ T : MarkedTangle I P,
      φ (MullerSkein.mk o P R q T) = MullerSkein.mk o' P' R q (T.image h)) :
    φ = (MullerSkein.map h R q).toLinearMap := by
  refine LinearMap.ext fun x => ?_
  induction x using MullerSkein.induction_on with
  | hmk T => rw [hφ, AlgHom.toLinearMap_apply, map_mk]
  | hzero => rw [map_zero, map_zero]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]
  | hsmul r x hx => rw [map_smul, map_smul, hx]

/-- The setting of the source: over the ring of Laurent polynomials with integer coefficients
in a variable `v`, an eighth root of `q = v⁸`, the induced homomorphism is a homomorphism of
algebras over this ring that sends the class of a tangle to the class of its image. -/
theorem map_laurent_mk (h : IsMarkedInclusion o o' P P' j) (T : MarkedTangle I P) :
    MullerSkein.map h (LaurentPolynomial ℤ) ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ 8)
        (MullerSkein.mk o P _ _ T) = MullerSkein.mk o' P' _ _ (T.image h) :=
  map_mk h T

/-- Two homomorphisms of algebras on the skein algebra of a marked surface that agree on the
classes of tangles are equal. -/
theorem algHom_ext {A : Type*} [Semiring A] [Algebra R A]
    {F G : MullerSkein o P R q →ₐ[R] A}
    (h : ∀ T : MarkedTangle I P, F (MullerSkein.mk o P R q T) = G (MullerSkein.mk o P R q T)) :
    F = G := by
  refine AlgHom.ext fun x => ?_
  induction x using MullerSkein.induction_on with
  | hmk T => exact h T
  | hzero => rw [map_zero, map_zero]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]
  | hsmul r x hx => rw [map_smul, map_smul, hx]

/-! ### Functoriality -/

/-- The identity of a marked surface induces the identity of its skein algebra. -/
theorem map_id : MullerSkein.map (isMarkedInclusion_id o P) R q = AlgHom.id R _ :=
  algHom_ext fun T => by rw [map_mk, markedTangle_image_id, AlgHom.id_apply]

/-- A composite of inclusions of marked surfaces induces the composite of the induced
homomorphisms. -/
theorem map_comp {k : S' → S''} (hk : IsMarkedInclusion o' o'' P' P'' k)
    (hj : IsMarkedInclusion o o' P P' j) :
    MullerSkein.map (isMarkedInclusion_comp hk hj) R q =
      (MullerSkein.map hk R q).comp (MullerSkein.map hj R q) :=
  algHom_ext fun T => by
    rw [map_mk, markedTangle_image_comp hk hj, AlgHom.comp_apply, map_mk hj, map_mk hk]

/-- The induced homomorphism depends only on the map of surfaces: two proofs that a map is an
inclusion of marked surfaces give the same homomorphism. -/
theorem map_congr (h h' : IsMarkedInclusion o o' P P' j) :
    MullerSkein.map h R q = MullerSkein.map h' R q :=
  rfl

/-- An orientation-preserving diffeomorphism induces an isomorphism of skein algebras: the
induced homomorphism is bijective, and its inverse is induced by the inverse diffeomorphism. -/
theorem bijective_map_diffeomorph (Φ : S ≃ₘ^∞⟮I, I'⟯ S') (ho : o.Preserves o' Φ) (P : Set S) :
    Bijective (MullerSkein.map (isMarkedInclusion_diffeomorph Φ ho P) R q) ∧
      ∃ hΨ : IsMarkedInclusion o' o (Φ '' P) P Φ.symm, ∀ x,
        MullerSkein.map hΨ R q (MullerSkein.map (isMarkedInclusion_diffeomorph Φ ho P) R q x) =
          x := by
  have hΨ : IsMarkedInclusion o' o (Φ '' P) P Φ.symm := by
    have h := isMarkedInclusion_diffeomorph Φ.symm ho.diffeomorph_symm (Φ '' P)
    rwa [Φ.symm_image_image] at h
  have h1 : (MullerSkein.map hΨ R q).comp
      (MullerSkein.map (isMarkedInclusion_diffeomorph Φ ho P) R q) = AlgHom.id R _ :=
    algHom_ext fun T => by
      rw [AlgHom.comp_apply, map_mk, map_mk, AlgHom.id_apply]
      refine congrArg _ (StatedTangle.ext_of_fst_eq ?_)
      rw [markedTangle_image_fst, markedTangle_image_fst, Set.image_image]
      refine (Set.image_congr fun p _ => ?_).trans (Set.image_id _)
      exact Prod.ext (Φ.symm_apply_apply p.1) rfl
  have h2 : (MullerSkein.map (isMarkedInclusion_diffeomorph Φ ho P) R q).comp
      (MullerSkein.map hΨ R q) = AlgHom.id R _ :=
    algHom_ext fun T => by
      rw [AlgHom.comp_apply, map_mk, map_mk, AlgHom.id_apply]
      refine congrArg _ (StatedTangle.ext_of_fst_eq ?_)
      rw [markedTangle_image_fst, markedTangle_image_fst, Set.image_image]
      refine (Set.image_congr fun p _ => ?_).trans (Set.image_id _)
      exact Prod.ext (Φ.apply_symm_apply p.1) rfl
  refine ⟨⟨fun x y hxy => ?_, fun y => ⟨MullerSkein.map hΨ R q y, ?_⟩⟩, hΨ, fun x => ?_⟩
  · have hx := DFunLike.congr_fun h1 x
    have hy := DFunLike.congr_fun h1 y
    rw [AlgHom.comp_apply, AlgHom.id_apply] at hx hy
    rw [← hx, ← hy, hxy]
  · exact DFunLike.congr_fun h2 y
  · exact DFunLike.congr_fun h1 x

/-! ### Examples -/

/-- The example of the source: when more points of a surface are marked, the homomorphism induced
by the identity sends the class of a tangle to the class of the same tangle, which is also a
tangle for the larger set of marked points. -/
theorem map_id_of_subset_mk (o : Manifold.Orientation I S) {P Q : Set S} (hPQ : P ⊆ Q)
    (hQ : ∀ x ∈ Q, connectedComponentIn Q x = {x}) (T : MarkedTangle I P) :
    ∃ U : MarkedTangle I Q, U.1 = T.1 ∧
      MullerSkein.map (isMarkedInclusion_id_of_subset o hPQ hQ) R q (MullerSkein.mk o P R q T) =
        MullerSkein.mk o Q R q U := by
  refine ⟨T.image (isMarkedInclusion_id_of_subset o hPQ hQ), ?_, map_mk _ T⟩
  refine Prod.ext ?_ (funext fun l => ?_)
  · rw [markedTangle_image_fst, Prod.map_id, Set.image_id]
  · rw [markedTangle_image_snd, Prod.map_id, Set.image_id]

/-- The example of the source, with its hypothesis: when more points of a surface are marked,
the marked points of the target being isolated from each other, the identity is an inclusion of
marked surfaces, and the induced homomorphism sends the class of a tangle to the class of the
same tangle. -/
theorem exists_map_id_of_subset_mk (o : Manifold.Orientation I S) {P Q : Set S} (hPQ : P ⊆ Q)
    (hQ : ∀ x ∈ Q, connectedComponentIn Q x = {x}) :
    ∃ h : IsMarkedInclusion o o P Q id, ∀ T : MarkedTangle I P,
      ∃ U : MarkedTangle I Q, U.1 = T.1 ∧
        MullerSkein.map h R q (MullerSkein.mk o P R q T) = MullerSkein.mk o Q R q U :=
  ⟨isMarkedInclusion_id_of_subset o hPQ hQ, map_id_of_subset_mk o hPQ hQ⟩

/-- A piece whose boundary goes to the interior induces a homomorphism: the inclusion of the
closed half-space of dimension `n` in the Euclidean space of dimension `n`, without marked
points, is an inclusion of marked surfaces, and the induced homomorphism sends the class of a
tangle to the class of a tangle of the Euclidean space with the image bands. -/
theorem exists_map_halfSpace_val_mk (n : ℕ) [NeZero n]
    (w : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))))) :
    ∃ h : IsMarkedInclusion (Manifold.Orientation.ofModel (𝓡∂ n) w)
        (Manifold.Orientation.ofModel (𝓡 n) w) (∅ : Set (EuclideanHalfSpace n))
        (∅ : Set (EuclideanSpace ℝ (Fin n))) Subtype.val,
      ∀ T : MarkedTangle (𝓡∂ n) (∅ : Set (EuclideanHalfSpace n)),
        ∃ U : MarkedTangle (𝓡 n) (∅ : Set (EuclideanSpace ℝ (Fin n))),
          U.1.1 = Prod.map Subtype.val (id : ℝ → ℝ) '' T.1.1 ∧
            MullerSkein.map h R q (MullerSkein.mk _ _ R q T) = MullerSkein.mk _ _ R q U :=
  ⟨isMarkedInclusion_halfSpace_val n w, fun T =>
    ⟨T.image (isMarkedInclusion_halfSpace_val n w), markedTangle_image_fst _ T, map_mk _ T⟩⟩

/-- The inclusion of an open piece `U` of a surface sends the class of a tangle of `U` to the
class of the same tangle, seen in the surface. -/
theorem map_subtype_val_mk (o : Manifold.Orientation I S) (U : TopologicalSpace.Opens S)
    {Q : Set S} (hQ : ∀ x ∈ Q, connectedComponentIn Q x = {x})
    (T : MarkedTangle I (Subtype.val ⁻¹' Q : Set U)) (V : MarkedTangle I Q)
    (hV : V.1.1 = Prod.map Subtype.val (id : ℝ → ℝ) '' T.1.1) :
    MullerSkein.map (isMarkedInclusion_subtype_val o U hQ) R q
        (MullerSkein.mk (o.restrictOpens U) _ R q T) = MullerSkein.mk o Q R q V :=
  map_mk_of_fst_eq _ T V hV

/-- The induced homomorphism is not zero: over a nontrivial ring with `q + q⁻¹ = 1`, the image of
the unit is not zero.  For instance `q = -1` over the integers modulo `3`. -/
theorem map_one_ne_zero [T2Space S'] [Nontrivial R] (hq : (q : R) + ((q⁻¹ : Rˣ) : R) = 1)
    (h : IsMarkedInclusion o o' P P' j) : MullerSkein.map h R q 1 ≠ 0 := by
  rw [map_one, MullerSkein.one_def]
  exact MullerSkein.mk_ne_zero_of_hasSimpleEnds o' P' hq
    (StatedTangle.hasSimpleEnds_of_forall_eq_empty fun _ => rfl)

/-! ### Injectivity for more marked points on one surface -/

/-- The assertion of the source for its example: when more points of a surface are marked, the
marked points being isolated from each other, the homomorphism induced by the identity is
injective.  It has a linear left inverse, which sends the class of a tangle with all ends over
the smaller set of marked points to the class of the same tangle and the class of every other
tangle to zero. -/
theorem injective_map_id_of_subset (o : Manifold.Orientation I S) {P Q : Set S} (hPQ : P ⊆ Q)
    (hQ : ∀ x ∈ Q, connectedComponentIn Q x = {x}) :
    Injective (MullerSkein.map (isMarkedInclusion_id_of_subset o hPQ hQ) R q) ∧
      ∃ r : MullerSkein o Q R q →ₗ[R] MullerSkein o P R q,
        (∀ x, r (MullerSkein.map (isMarkedInclusion_id_of_subset o hPQ hQ) R q x) = x) ∧
        ∀ T : MarkedTangle I Q, (∃ p ∈ T.1.2 (), p.1 ∉ P) →
          r (MullerSkein.mk o Q R q T) = 0 := by
  have hsat : ∀ x ∈ P, connectedComponentIn Q x ⊆ P := fun x hx => by
    rw [hQ x (hPQ hx)]
    exact singleton_subset_iff.2 hx
  obtain ⟨r, hr, hr0⟩ := MullerSkein.exists_linearMap_restrict o hPQ hsat R q
  have key : ∀ x, r (MullerSkein.map (isMarkedInclusion_id_of_subset o hPQ hQ) R q x) = x := by
    intro x
    induction x using MullerSkein.induction_on with
    | hmk T =>
      rw [map_mk]
      exact hr _ T (by rw [markedTangle_image_fst, Prod.map_id, Set.image_id])
    | hzero => rw [map_zero, map_zero]
    | hadd x y hx hy => rw [map_add, map_add, hx, hy]
    | hsmul c x hx => rw [map_smul, map_smul, hx]
  exact ⟨LeftInverse.injective key, r, key, hr0⟩

omit [FiniteDimensional ℝ E] in
/-- The degenerate case of the source: without marked points in the source, the identity of a
surface is an inclusion of marked surfaces for every set of marked points of the target. -/
theorem isMarkedInclusion_id_empty (o : Manifold.Orientation I S) (P : Set S) :
    IsMarkedInclusion o o (∅ : Set S) P id :=
  ⟨contMDiff_id, injective_id, fun x => o.preservesAt_id x, fun _ hx => hx.elim,
    fun _ hx => hx.elim, fun _ hx => hx.elim⟩

/-- The homomorphism from the skein algebra of a surface without marked points to the skein
algebra of the surface with marked points is injective, and the class of a tangle with ends that
is not zero does not lie in its image. -/
theorem injective_map_id_empty (o : Manifold.Orientation I S) (P : Set S) :
    Injective (MullerSkein.map (isMarkedInclusion_id_empty o P) R q) ∧
      ∀ T : MarkedTangle I P, T.1.2 () ≠ ∅ → MullerSkein.mk o P R q T ≠ 0 →
        MullerSkein.mk o P R q T ∉
          Set.range (MullerSkein.map (isMarkedInclusion_id_empty o P) R q) := by
  obtain ⟨r, hr, hr0⟩ := MullerSkein.exists_linearMap_restrict o (empty_subset P)
    (fun x hx => hx.elim) R q
  have key : ∀ x, r (MullerSkein.map (isMarkedInclusion_id_empty o P) R q x) = x := by
    intro x
    induction x using MullerSkein.induction_on with
    | hmk T =>
      rw [map_mk]
      exact hr _ T (by rw [markedTangle_image_fst, Prod.map_id, Set.image_id])
    | hzero => rw [map_zero, map_zero]
    | hadd x y hx hy => rw [map_add, map_add, hx, hy]
    | hsmul c x hx => rw [map_smul, map_smul, hx]
  refine ⟨LeftInverse.injective key, fun T hT hne ⟨y, hy⟩ => hne ?_⟩
  obtain ⟨p, hp⟩ := nonempty_iff_ne_empty.2 hT
  have h0 : r (MullerSkein.mk o P R q T) = 0 := hr0 T ⟨p, hp, fun h => h⟩
  rw [← hy, key] at h0
  rw [← hy, h0, map_zero]

/-- An instance: the closed half-plane with the two marked points `(0, 0)` and `(0, 1)` on its
boundary line.  Over a nontrivial ring with `q + q⁻¹ = 1`, for instance the integers modulo `3`
with `q = -1`, the homomorphism from the skein algebra of the half-plane without marked points is
injective and not surjective: the class of the arc joining the two marked points is not in its
image. -/
theorem not_surjective_map_id_empty_halfPlane [Nontrivial R]
    (hq : (q : R) + ((q⁻¹ : Rˣ) : R) = 1) :
    Injective (MullerSkein.map (isMarkedInclusion_id_empty HalfPlaneBand.halfPlaneOrientation
        MarkedHalfPlane.marks) R q) ∧
      ¬Surjective (MullerSkein.map (isMarkedInclusion_id_empty
        HalfPlaneBand.halfPlaneOrientation MarkedHalfPlane.marks) R q) := by
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  refine ⟨(injective_map_id_empty _ _).1, fun hsurj => ?_⟩
  have hh : (1 : ℝ) < |(0 : ℝ) - 2| := by norm_num
  refine (injective_map_id_empty (R := R) (q := q) HalfPlaneBand.halfPlaneOrientation
    MarkedHalfPlane.marks).2 (MarkedHalfPlane.uTurn 0 2 hh) ?_ ?_ (hsurj _)
  · have hne : ((MarkedHalfPlane.uTurn 0 2 hh).1.2 ()).Nonempty := by
      unfold MarkedHalfPlane.uTurn
      exact ⟨_, (mem_arcTangle_ends _ () () () _).2
        ⟨0, ⟨by norm_num, by norm_num⟩, Or.inl ⟨rfl, rfl⟩⟩⟩
    exact nonempty_iff_ne_empty.1 hne
  · exact MullerSkein.mk_ne_zero_of_hasSimpleEnds _ _ hq
      (MarkedHalfPlane.uTurn_hasSimpleEnds 0 2 hh)

/-- Such a ring exists: the integers modulo `3` with `q = -1`. -/
theorem not_surjective_map_id_empty_halfPlane_zmod :
    ¬Surjective (MullerSkein.map (isMarkedInclusion_id_empty
      HalfPlaneBand.halfPlaneOrientation MarkedHalfPlane.marks) (ZMod 3) (-1)) :=
  (not_surjective_map_id_empty_halfPlane (by decide)).2

end

end Skein.MullerFunctorialitySanity
