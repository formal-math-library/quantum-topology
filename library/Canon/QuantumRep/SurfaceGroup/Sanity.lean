/-
Tests for the quantum representations of surface groups.
-/
import Canon.QuantumRep.SurfaceGroup
import Canon.Lemmas.Surface.PointPush.Hom
import Canon.Lemmas.QuantumRep.Homomorphism
import Canon.Lemmas.QuantumRep.Radical
import Canon.Lemmas.QuantumRep.Colour
import Canon.Lemmas.Surface.PointPush.ClosedSurface
import Canon.Lemmas.QuantumRep.ThickenedStandard
import Canon.Lemmas.QuantumRep.EmbeddedSurface
import Canon.Lemmas.QuantumRep.FiniteImage.FiniteDimensional
import Canon.Lemmas.QuantumRep.StandardLine
import Canon.Lemmas.QuantumRep.StandardRank
import Canon.Lemmas.Surface.Puncture
import Canon.Lemmas.QuantumRep.PointBand
import Canon.Lemmas.QuantumRep.OtherDimension
import Canon.Lemmas.QuantumRep.TorusPush.Detect
import Canon.Lemmas.QuantumRep.PuncturedClosedFinite
import Canon.Lemmas.QuantumRep.DiscBand
import Canon.Lemmas.QuantumRep.ForgetPoint
import Canon.Lemmas.QuantumRep.SpherePoint
import Canon.Lemmas.QuantumRep.ColourOne
import Canon.Lemmas.Surface.DiscType
import Canon.Manifold3.MappingTorus
import Canon.QuantumRep.Image
import Canon.Lemmas.QuantumRep.FiniteImage.Assembly
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Tests for `QuantumRep.surfaceGroupRep`

The general tests are stated for a finite-dimensional Hausdorff manifold `S` without boundary,
with an orientation `o` and a point `x₀`, where every loop has a point push, at a level `r` and a
primitive `4 r`-th root of unity `A`.

* The level: at level `2` the parameter satisfies `A ^ 4 = -1`, so that on the plane the band
  around the base point of the one colour `0` is zero while the class of the empty link is not
  (`surfaceGroupRep_plane_unitCircle`); at level `3` the parameters are the primitive twelfth
  roots of unity (`rootOrder_surfaceGroupRep_level_three`).
* The factor of index `i` is the one where the base point has the colour `i`, numbered from `0`:
  there a band around the base point acts by the scalar of the colour `i`
  (`surfaceGroupRep_apply_loop`).
* The representation is a homomorphism from the fundamental group to the product of the groups
  of automorphisms (`surfaceGroupRep_one`, `surfaceGroupRep_mul`, `surfaceGroupRep_inv`,
  `surfaceGroupRep_zpow`); so conjugate classes have images of the same kind
  (`isOfFinOrder_surfaceGroupRep_conj_iff`) and a power of a class with an image of finite order
  has an image of finite order (`isOfFinOrder_surfaceGroupRep_zpow`).
* Every class fixes the class of the empty link (`surfaceGroupRep_mk_empty`).
* Its value on classes of framed links: the factor of colour `i` moves a link by the end of any
  isotopy that drags the base point around a loop of the given class
  (`surfaceGroupRep_mk_of_isotopy`).
* On the standard closed surface of genus `g ≥ 2` the image of the loop around the first hole
  moves link classes by a diffeomorphism that is not isotopic to the identity relative to the base
  point (`exists_isotopy_surfaceGroupRep_standardLoopZero`).
* On the standard closed surface of genus `g ≥ 2` at level `2` no class sends the class of the
  empty link to zero, so the space on which the representation acts there is not the zero space
  (`surfaceGroupRep_standard_mk_empty_ne_zero`).
* At level `3` there, at every primitive twelfth root of unity, the factor of the colour `0` does
  not send the class of the empty link to zero
  (`surfaceGroupRep_standard_level_three_mk_empty_ne_zero`), and there is a band around the base
  point whose class it sends to minus the class of the empty link, not zero: the scalar `-1` of
  the colour `0` at this level (`exists_band_surfaceGroupRep_standard_level_three`).
* At level `3` there, for the orientation of the model, the space of the factor of the colour
  `0` has dimension at least `3`
  (`three_le_finrank_surfaceGroupRep_standard_level_three`), so it is no line, as it would be if
  the relations left only the scalars of the endomorphisms, and every class keeps two link classes
  independent of that of the empty link (`exists_linearIndependent_surfaceGroupRep_standard`).
* Point pushes act non-trivially: on the torus with one hole, at level `3` and at every primitive
  twelfth root of unity, the class of the loop once along the longitude moves the class of a band
  over a meridian in the factor of the colour `1`, so this factor is neither the identity nor is
  its operator space spanned by the class of the empty link
  (`exists_surfaceGroupRep_holedTorus_apply_ne`, `surfaceGroupRep_holedTorus_ne_one`,
  `exists_ne_smul_mk_empty_holedTorus`).
* At every level, on a surface of finite type without boundary, closed ones included, the spaces
  on which the factors act are finite-dimensional (`finite_operatorSpace_surfaceGroupRep`); at
  level `2` on the closed surface of genus `g ≥ 2` the space is a line, as the endomorphisms of
  the line `V_4`, and the representation is trivial
  (`finrank_and_surfaceGroupRep_standard_level_two`).
* Each factor takes its values in the image of the mapping class group of the surface with the
  coloured base point (`surfaceGroupRep_mem_projectiveImage`); at the levels `2`, `3`, `4` and `6`
  every class, the simple ones among them, has an image of finite order
  (`isOfFinOrder_surfaceGroupRep_of_small_level`).
* Infinite order in the product means infinite order for some colour
  (`not_isOfFinOrder_surfaceGroupRep_iff`); for `r ≤ 1` there are no colours and every image has
  finite order (`isOfFinOrder_surfaceGroupRep_of_le_one`).
* The radical is at work: on the torus with a marked point the skein module is
  infinite-dimensional and a non-zero skein is zero in every factor
  (`exists_ne_zero_skein_mk_eq_zero_surfaceGroupRep_torus`).
* On the sphere at level `3` the class of the empty link, the identity operator, is zero in the
  factor of the colour `1`, as it must be where the theory has the zero space
  (`surfaceGroupRep_sphere_level_three_mk_empty_eq_zero`).
* The exact dimensions: on the sphere with one point at level `3` the spaces of the factors of
  the colours `0` and `1` have the dimensions `1` and `0`, those of `End V_6(S², n)`
  (`finrank_surfaceGroupRep_sphere_level_three`).
* The scalars of the colours by value: on the plane at level `3` a band around the base point is
  sent to minus the class of the empty link by the factor of the colour `0` and to that class by
  the factor of the colour `1`, neither image being zero
  (`exists_band_surfaceGroupRep_plane_level_three`).
* On the torus, where point pushes are trivial, the representation is trivial
  (`surfaceGroupRep_torus`).
* Outside the surfaces, the stated default: on a manifold whose dimension is not two every
  image is the identity (`surfaceGroupRep_eq_one_of_finrank_ne_two`), and the spaces on which
  its factors act are zero when the manifold has a second point
  (`subsingleton_operatorSpace_of_finrank_ne_two`); the real line is an example
  (`surfaceGroupRep_realLine`).
-/

namespace QuantumRep.SurfaceGroupSanity

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (x₀ : S) (r : ℕ) (A : {A : ℂˣ // IsPrimitiveRoot A (4 * r)})

omit [FiniteDimensional ℝ E] in
/-- With a single marked point, every mapping class preserves its colour. -/
theorem preservesColours_const (n : ℕ) (φ : Surface.Mod o {x₀}) :
    PreservesColours (fun _ : S => n) φ :=
  preservesColours_of_forall_eq (fun _ _ _ _ => rfl) φ

/-- An element of the operator space of the colour `n` of the base point, with the colour as an
index of its type: the tests below name the colour they are about. -/
structure ColouredClass (o : Manifold.Orientation I S) (x₀ : S) (A : ℂˣ) (n : ℕ) where
  /-- The element. -/
  val : OperatorSpace o {x₀} A 0 (fun _ => n)

/-- The class of a framed link, for a base point of the colour `n`. -/
noncomputable def ColouredClass.of (o : Manifold.Orientation I S) (x₀ : S) (A : ℂˣ) (n : ℕ)
    (L : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured ({x₀} : Set S) × ℝ)) :
    ColouredClass o x₀ A n :=
  ⟨OperatorSpace.mk o {x₀} A 0 (fun _ => n) L⟩

/-- The value of an automorphism of the space of the colour `n` at an element of that colour. -/
noncomputable def ColouredClass.image {o : Manifold.Orientation I S} {x₀ : S} {A : ℂˣ} {n : ℕ}
    (T : OperatorSpace o {x₀} A 0 (fun _ => n) ≃ₗ[ℂ] OperatorSpace o {x₀} A 0 (fun _ => n))
    (x : ColouredClass o x₀ A n) : OperatorSpace o {x₀} A 0 (fun _ => n) :=
  T x.val

/-- The order `n` of the roots of unity that a construction takes as its parameter, when the
parameter ranges over the primitive `n`-th roots of unity among the units of `ℂ`. -/
def rootOrder {n : ℕ} {β : {A : ℂˣ // IsPrimitiveRoot A n} → Sort*} (_ : ∀ A, β A) : ℕ :=
  n

/-- A band around the single marked point is the scalar of its colour.  Here `e` maps the closed
unit disc of `ℂ` onto a closed disc of `S` centred at `x₀`, the framed link `L` has no point above
this disc, and `L'` is `L` with the band of height `[-1, 1]` above the boundary circle of the
disc. -/
theorem mk_band_basePoint [T1Space S] (B : ℂˣ) (n : ℕ)
    {L L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured ({x₀} : Set S) × ℝ)} {e : ℂ → S}
    (he0 : e 0 = x₀) (hec : ContinuousOn e (Metric.closedBall 0 1))
    (hei : Set.InjOn e (Metric.closedBall 0 1))
    (hL : Disjoint (shadow L) ((e '' Metric.closedBall 0 1) ×ˢ Set.univ))
    (hL' : shadow L' = shadow L ∪ (e '' Metric.sphere 0 1) ×ˢ Set.Icc (-1) 1) :
    OperatorSpace.mk o {x₀} B 0 (fun _ => n) L' =
      peripheralValue (B : ℂ) n • OperatorSpace.mk o {x₀} B 0 (fun _ => n) L := by
  have hmem : Skein.SkeinModule.mk
        (Skein.thickenedOrientation (o.restrictOpens (punctured ({x₀} : Set S)))) ℂ B L' -
      peripheralValue (B : ℂ) ((fun _ : S => n) (e 0)) •
        Skein.SkeinModule.mk
          (Skein.thickenedOrientation (o.restrictOpens (punctured ({x₀} : Set S)))) ℂ B L ∈
      relations (Skein.thickenedOrientation (o.restrictOpens (punctured ({x₀} : Set S)))) B 0
        (fun _ => n) := by
    refine Submodule.mem_sup_right (Submodule.subset_span (Or.inl ?_))
    refine ⟨L, L', e, he0 ▸ Set.mem_singleton _, hec, hei, ?_, hL, hL', rfl⟩
    rw [closure_singleton, he0]
    exact Set.inter_eq_right.2
      (Set.singleton_subset_iff.2 ⟨0, Metric.mem_closedBall_self zero_le_one, he0⟩)
  have h0 := (Submodule.Quotient.mk_eq_zero (relations
    (Skein.thickenedOrientation (o.restrictOpens (punctured ({x₀} : Set S)))) B 0
    (fun _ => n))).2 hmem
  rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, sub_eq_zero] at h0
  exact h0

section Boundaryless

variable [T2Space S] [BoundarylessManifold I S]

omit [BoundarylessManifold I S] in
/-- **The spaces are finite-dimensional, as `End V_p(S, i)` is.**  On a surface of genus `g`
with punctures and without boundary, closed ones included, at every level the operator space on
which the factor of the colour `i` acts is a finite-dimensional vector space: the radical is so
large that it leaves only finitely many independent skeins of the thickened punctured surface,
whose skein module is infinite-dimensional. -/
theorem finite_operatorSpace_surfaceGroupRep (hE : Module.finrank ℝ E = 2) {g p : ℕ}
    (hS : Surface.IsOfType S g 0 p) (i : Fin (r - 1)) :
    Module.Finite ℂ (OperatorSpace o {x₀} (A : ℂˣ) 0 (fun _ => (i : ℕ))) := by
  classical
  have hmem : ∀ x : S, x ∈ punctured ({x₀} : Set S) ↔ x ∉ ({x₀} : Finset S) := fun x => by
    simp [mem_punctured]
  have hV : Surface.IsOfType (punctured ({x₀} : Set S)) g 0 (p + ({x₀} : Finset S).card) :=
    (hS.compl_finset {x₀}).of_homeomorph ((Homeomorph.refl S).subtype fun x => (hmem x).symm)
  have hr : 0 < r := by
    have := i.2
    omega
  have := finite_radicalQuotient hE (o.restrictOpens (punctured ({x₀} : Set S))) hV (A : ℂˣ) hr
    ((IsPrimitiveRoot.coe_units_iff.mpr A.2).pow (by omega) rfl)
  exact Module.Finite.of_surjective
    (Submodule.factor (show radical (Skein.thickenedOrientation
        (o.restrictOpens (punctured ({x₀} : Set S)))) (A : ℂˣ) ≤
      relations (Skein.thickenedOrientation (o.restrictOpens (punctured ({x₀} : Set S))))
        (A : ℂˣ) 0 (fun _ => (i : ℕ)) from le_sup_left))
    (Submodule.factor_surjective _)

end Boundaryless

/-- **Level `2`: the base point of colour `0` is invisible.**  At level `2` the parameter is a
primitive `8`-th root of unity, so `A ^ 4 = -1`, and the one factor belongs to the colour `0`.
On the plane with the origin as base point it sends the band over the unit circle around the
base point to zero, the value of a trivial loop at this parameter, and it does not send the
class of the empty link to zero.  For a base point of the colour `1` the band would be twice the
class of the empty link, and the two could not both hold. -/
theorem surfaceGroupRep_plane_unitCircle (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ)
    (A : {A : ℂˣ // IsPrimitiveRoot A (4 * 2)}) (γ : FundamentalGroup ℂ 0) (i : Fin (2 - 1))
    {K : Skein.FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (punctured ({0} : Set ℂ) × ℝ)}
    (hK : shadow K = Metric.sphere 0 1 ×ˢ Set.Icc (-1) 1) :
    surfaceGroupRep o 0 2 A γ i (OperatorSpace.mk _ _ _ _ _ K) = 0 ∧
      surfaceGroupRep o 0 2 A γ i (OperatorSpace.mk _ _ _ _ _ ∅) ≠ 0 := by
  have hA : ((A : ℂˣ) : ℂ) ^ 4 = -1 :=
    ((IsPrimitiveRoot.coe_units_iff.mpr A.2).pow (by norm_num) rfl).eq_neg_one_of_two_right
  have hi : (i : ℕ) = 0 := by
    have := i.2
    omega
  have hempty : shadow (∅ : Skein.FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ))
      (punctured ({0} : Set ℂ) × ℝ)) = ∅ := by
    simp [shadow, Skein.FramedLink.coe_empty]
  have hL : Disjoint (shadow (∅ : Skein.FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ))
      (punctured ({0} : Set ℂ) × ℝ))) ((id '' Metric.closedBall (0 : ℂ) 1) ×ˢ Set.univ) := by
    rw [hempty]
    exact Set.empty_disjoint _
  have hL' : shadow K = shadow (∅ : Skein.FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ))
      (punctured ({0} : Set ℂ) × ℝ)) ∪ (id '' Metric.sphere (0 : ℂ) 1) ×ˢ Set.Icc (-1) 1 := by
    rw [hempty, hK, Set.image_id, Set.empty_union]
  have hband := mk_band_basePoint o 0 (A : ℂˣ) i (e := id) rfl continuousOn_id
    (Set.injOn_id _) hL hL'
  have hp : peripheralValue ((A : ℂˣ) : ℂ) (i : ℕ) = 0 := by
    rw [hi]
    exact peripheralValue_eq_zero_of_pow_four hA Even.zero
  have hfix : surfaceGroupRep o 0 2 A γ i (OperatorSpace.mk _ _ _ _ _ ∅) =
      OperatorSpace.mk _ _ _ _ _ ∅ := by
    refine rep_mk_of_shadow (preservesColours_const o 0 _ _)
      (Surface.Mod.pointPush o 0 BoundarylessManifold.isInteriorPoint γ).out
      (QuotientGroup.out_eq' _) ?_
    rw [hempty, Set.image_empty]
  constructor
  · rw [hband, hp, zero_smul, map_zero]
  · rw [hfix]
    refine OperatorSpace.mk_empty_ne_zero_plane Complex.finrank_real_complex o {0} hA 0 _
      fun _ _ => ?_
    rw [hi]
    exact ⟨0, rfl⟩

section Boundaryless

variable [T2Space S] [BoundarylessManifold I S]

/-- **The colour of the base point.**  In the factor of index `i` the base point carries the
colour `i`, in the numbering from `0`: a band over a small circle around the base point can be
removed from a framed link at the cost of the scalar `peripheralValue A i`, also after the image
of a class of the fundamental group has been applied. -/
theorem surfaceGroupRep_apply_loop (γ : FundamentalGroup S x₀) (i : Fin (r - 1))
    {L L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured ({x₀} : Set S) × ℝ)} {e : ℂ → S}
    (he0 : e 0 = x₀) (hec : ContinuousOn e (Metric.closedBall 0 1))
    (hei : Set.InjOn e (Metric.closedBall 0 1))
    (hL : Disjoint (shadow L) ((e '' Metric.closedBall 0 1) ×ˢ Set.univ))
    (hL' : shadow L' = shadow L ∪ (e '' Metric.sphere 0 1) ×ˢ Set.Icc (-1) 1) :
    ColouredClass.image (surfaceGroupRep o x₀ r A γ i) (.of o x₀ (A : ℂˣ) (i : ℕ) L') =
      peripheralValue ((A : ℂˣ) : ℂ) i •
        ColouredClass.image (surfaceGroupRep o x₀ r A γ i) (.of o x₀ (A : ℂˣ) (i : ℕ) L) := by
  change surfaceGroupRep o x₀ r A γ i (OperatorSpace.mk o {x₀} (A : ℂˣ) 0 (fun _ => (i : ℕ)) L') =
    _ • surfaceGroupRep o x₀ r A γ i (OperatorSpace.mk o {x₀} (A : ℂˣ) 0 (fun _ => (i : ℕ)) L)
  rw [mk_band_basePoint o x₀ (A : ℂˣ) i he0 hec hei hL hL', map_smul]

/-- **The parameters of level `3`.**  At level `3`, that is `p = 6`, the parameter of the
representation ranges over the primitive twelfth roots of unity: `12 = 2 p`. -/
theorem rootOrder_surfaceGroupRep_level_three :
    rootOrder (fun A => surfaceGroupRep (Surface.standardOrientation 2)
      (Surface.PointPush.standardBase 2 le_rfl) 3 A 1) = 12 := by
  decide

/-- For `r ≤ 1` there are no colours: the product of the automorphism groups is trivial and
every image has finite order. -/
theorem isOfFinOrder_surfaceGroupRep_of_le_one (hr : r ≤ 1) (γ : FundamentalGroup S x₀) :
    IsOfFinOrder (surfaceGroupRep o x₀ r A γ) := by
  have h0 : r - 1 = 0 := by omega
  apply IsOfFinOrder.pi
  intro i
  exact absurd i.2 (by omega)

/-- The image of a class has infinite order in the product exactly when its factor at some
colour has infinite order. -/
theorem not_isOfFinOrder_surfaceGroupRep_iff (γ : FundamentalGroup S x₀) :
    ¬ IsOfFinOrder (surfaceGroupRep o x₀ r A γ) ↔
      ∃ i, ¬ IsOfFinOrder (surfaceGroupRep o x₀ r A γ i) := by
  constructor
  · intro h
    by_contra hne
    exact h (IsOfFinOrder.pi fun i => by_contra fun hi => hne ⟨i, hi⟩)
  · rintro ⟨i, hi⟩ h
    exact hi (h.apply i)

/-- The trivial class is sent to the identity. -/
theorem surfaceGroupRep_one : surfaceGroupRep o x₀ r A 1 = 1 := by
  funext i
  simp only [surfaceGroupRep, Surface.Mod.pointPush_one]
  exact rep_one _

/-- Every class fixes the class of the empty link, in every factor: a conjugation fixes the
identity operator. -/
theorem surfaceGroupRep_mk_empty (γ : FundamentalGroup S x₀) :
    ∀ i, surfaceGroupRep o x₀ r A γ i (OperatorSpace.mk _ _ _ _ _ ∅) =
      OperatorSpace.mk _ _ _ _ _ ∅ := by
  intro i
  have hs : shadow (∅ : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured ({x₀} : Set S) × ℝ)) =
      Prod.map (Surface.Mod.pointPush o x₀ BoundarylessManifold.isInteriorPoint γ).out id ''
        shadow (∅ : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured ({x₀} : Set S) × ℝ)) := by
    unfold shadow
    rw [Skein.FramedLink.coe_empty, Set.image_empty, Set.image_empty]
  exact rep_mk_of_shadow (preservesColours_const o x₀ _ _)
    (Surface.Mod.pointPush o x₀ BoundarylessManifold.isInteriorPoint γ).out
    (QuotientGroup.out_eq' _) hs

/-- The representation is multiplicative. -/
theorem surfaceGroupRep_mul (γ δ : FundamentalGroup S x₀) :
    surfaceGroupRep o x₀ r A (γ * δ) =
      surfaceGroupRep o x₀ r A γ * surfaceGroupRep o x₀ r A δ := by
  funext i
  simp only [surfaceGroupRep, Pi.mul_apply, Surface.Mod.pointPush_mul]
  exact rep_mul (preservesColours_const o x₀ _ _) (preservesColours_const o x₀ _ _)

/-- The representation sends inverses to inverses. -/
theorem surfaceGroupRep_inv (γ : FundamentalGroup S x₀) :
    surfaceGroupRep o x₀ r A γ⁻¹ = (surfaceGroupRep o x₀ r A γ)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← surfaceGroupRep_mul, inv_mul_cancel, surfaceGroupRep_one]

/-- The representation sends powers to powers. -/
theorem surfaceGroupRep_zpow (γ : FundamentalGroup S x₀) (k : ℤ) :
    surfaceGroupRep o x₀ r A (γ ^ k) = surfaceGroupRep o x₀ r A γ ^ k :=
  map_zpow (MonoidHom.mk' (surfaceGroupRep o x₀ r A) (surfaceGroupRep_mul o x₀ r A)) γ k

/-- Conjugate classes are sent to elements of finite order together. -/
theorem isOfFinOrder_surfaceGroupRep_conj_iff (γ δ : FundamentalGroup S x₀) :
    IsOfFinOrder (surfaceGroupRep o x₀ r A (δ * γ * δ⁻¹)) ↔
      IsOfFinOrder (surfaceGroupRep o x₀ r A γ) := by
  rw [surfaceGroupRep_mul, surfaceGroupRep_mul, surfaceGroupRep_inv]
  have hc : IsConj (surfaceGroupRep o x₀ r A γ)
      (surfaceGroupRep o x₀ r A δ * surfaceGroupRep o x₀ r A γ *
        (surfaceGroupRep o x₀ r A δ)⁻¹) :=
    isConj_iff.2 ⟨_, rfl⟩
  exact ⟨hc.symm.isOfFinOrder, hc.isOfFinOrder⟩

/-- If a class is sent to an element of finite order, so are its powers: this is why the
conjecture for surface groups leaves out the powers of simple elements. -/
theorem isOfFinOrder_surfaceGroupRep_zpow {s : FundamentalGroup S x₀}
    (h : IsOfFinOrder (surfaceGroupRep o x₀ r A s)) (k : ℤ) :
    IsOfFinOrder (surfaceGroupRep o x₀ r A (s ^ k)) := by
  rw [surfaceGroupRep_zpow]
  exact h.zpow

/-- **Value on classes of framed links.**  Let `F` be a smooth isotopy of `S` from the identity
along which the base point runs through a loop `q` of class `γ`.  Then every factor of the image
of `γ` sends the class of a framed link `L` to the class of any framed link whose shadow is the
image of the shadow of `L` under `F 1 × id`. -/
theorem surfaceGroupRep_mk_of_isotopy {F : ℝ → S ≃ₜ S} (hF : ∀ t, F t ∈ Surface.diffeoGroup o ∅)
    (hFs : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × S => F p.1 p.2)) (hF0 : F 0 = 1)
    {q : Path x₀ x₀} (hq : ∀ t : unitInterval, q t = F t x₀)
    {L L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured ({x₀} : Set S) × ℝ)}
    (h : shadow L' = Prod.map (F 1) id '' shadow L) :
    ∀ i, surfaceGroupRep o x₀ r A (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) i
        (OperatorSpace.mk _ _ _ _ _ L) = OperatorSpace.mk _ _ _ _ _ L' := by
  intro i
  have hx : F 1 x₀ = x₀ := by
    have h1 := hq 1
    rw [q.target] at h1
    exact h1.symm
  have h1 : F 1 ∈ Surface.diffeoGroup o {x₀} :=
    Surface.mem_diffeoGroup_singleton_iff.2 ⟨hF 1, hx⟩
  have hpush : Surface.Mod.IsPointPush o x₀
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q))
      (QuotientGroup.mk ⟨F 1, h1⟩) :=
    ⟨F, hF, hFs, hF0, h1, q, hq, rfl, rfl⟩
  exact rep_mk_of_shadow (preservesColours_const o x₀ _ _) ⟨F 1, h1⟩
    (hpush.eq_pointPush BoundarylessManifold.isInteriorPoint) h

/-- The factor of the colour `i` takes its values in the image of the quantum representation of
the mapping class group of the surface with the base point of colour `i`. -/
theorem surfaceGroupRep_mem_projectiveImage (γ : FundamentalGroup S x₀) (i : Fin (r - 1)) :
    surfaceGroupRep o x₀ r A γ i ∈
      projectiveImage o ({x₀} : Set S) (A : ℂˣ) 0 (fun _ => (i : ℕ)) (Set.finite_singleton x₀) :=
  ⟨_, preservesColours_const o x₀ _ _, rfl⟩

/-- **The small levels.**  At the levels `2`, `3`, `4` and `6` the mapping class group of a
surface of finite type with one coloured point acts through a finite group, so every class of
the fundamental group, the simple ones among them, has an image of finite order; this is why the
conjecture asks for large levels. -/
theorem isOfFinOrder_surfaceGroupRep_of_small_level (hE : Module.finrank ℝ E = 2) {g p : ℕ}
    (hS : Surface.IsOfType S g 0 p) (hr : r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 6)
    (γ : FundamentalGroup S x₀) : IsOfFinOrder (surfaceGroupRep o x₀ r A γ) := by
  classical
  have hmem : ∀ x : S, x ∈ punctured ({x₀} : Set S) ↔ x ∉ ({x₀} : Finset S) := fun x => by
    simp [mem_punctured]
  have hV : Surface.IsOfType (punctured ({x₀} : Set S)) g 0 (p + ({x₀} : Finset S).card) :=
    (hS.compl_finset {x₀}).of_homeomorph ((Homeomorph.refl S).subtype fun x => (hmem x).symm)
  have hA : IsPrimitiveRoot ((A : ℂˣ) : ℂ) (4 * r) := IsPrimitiveRoot.coe_units_iff.mpr A.2
  have := finite_radicalQuotient hE (o.restrictOpens (punctured ({x₀} : Set S))) hV (A : ℂˣ)
    (show 0 < r by omega) (hA.pow (by omega) rfl)
  refine IsOfFinOrder.pi fun i => ?_
  have hfin := finite_setOf_rep_of_level o ({x₀} : Set S) (A : ℂˣ) 0 (fun _ => (i : ℕ)) hr hA
  have : Finite (projectiveImage o ({x₀} : Set S) (A : ℂˣ) 0 (fun _ => (i : ℕ))
      (Set.finite_singleton x₀)) := hfin.to_subtype
  exact (Subgroup.subtype _).isOfFinOrder (isOfFinOrder_of_finite
    (⟨_, surfaceGroupRep_mem_projectiveImage o x₀ r A γ i⟩ : projectiveImage o ({x₀} : Set S)
      (A : ℂˣ) 0 (fun _ => (i : ℕ)) (Set.finite_singleton x₀)))

end Boundaryless

section OtherDimension

variable [T2Space S]

/-- **Outside the surfaces: the zero space.**  Let the dimension of the manifold `S` not be two,
and let `S` have a point besides the base point.  Then each of the spaces on which the factors
of the representation act is zero: the thickening of `S` without its base point has no
orientation-preserving map into `ℝ³`. -/
theorem subsingleton_operatorSpace_of_finrank_ne_two [Nontrivial S]
    (h : Module.finrank ℝ E ≠ 2) (i : Fin (r - 1)) :
    Subsingleton (OperatorSpace o {x₀} (A : ℂˣ) 0 fun _ => (i : ℕ)) := by
  obtain ⟨y, hy⟩ := exists_ne x₀
  have : Nonempty (punctured ({x₀} : Set S)) :=
    ⟨⟨y, mem_punctured.2 (by rwa [closure_singleton, Set.mem_singleton_iff])⟩⟩
  exact OperatorSpace.subsingleton_of_finrank_ne_two o {x₀} (A : ℂˣ) 0 _ h

variable [BoundarylessManifold I S]

/-- **Outside the surfaces: the identity.**  On a manifold without boundary whose dimension is
not two the image of every class of the fundamental group is the identity.  If the base point
is the only point, the fundamental group is trivial; otherwise the factors act on zero
spaces. -/
theorem surfaceGroupRep_eq_one_of_finrank_ne_two (h : Module.finrank ℝ E ≠ 2)
    (γ : FundamentalGroup S x₀) : surfaceGroupRep o x₀ r A γ = 1 := by
  rcases subsingleton_or_nontrivial S with hS | hS
  · have : Nonempty S := ⟨x₀⟩
    rw [Subsingleton.elim γ 1, surfaceGroupRep_one]
  · funext i
    have := subsingleton_operatorSpace_of_finrank_ne_two o x₀ r A h i
    ext y
    exact Subsingleton.elim _ _

/-- **The real line.**  The real line with its standard orientation and the base point `0` is a
manifold without boundary of dimension one.  At every level the factors of the representation
of its fundamental group act on zero spaces, and the image of every class is the identity. -/
theorem surfaceGroupRep_realLine (r : ℕ) (A : {A : ℂˣ // IsPrimitiveRoot A (4 * r)})
    (γ : FundamentalGroup ℝ 0) :
    (∀ i : Fin (r - 1),
        Subsingleton (OperatorSpace Manifold3.realLine {(0 : ℝ)} (A : ℂˣ) 0 fun _ => (i : ℕ))) ∧
      surfaceGroupRep Manifold3.realLine 0 r A γ = 1 :=
  ⟨subsingleton_operatorSpace_of_finrank_ne_two _ _ r A (by simp),
    surfaceGroupRep_eq_one_of_finrank_ne_two _ _ r A (by simp) γ⟩

end OtherDimension

section Closed

open Surface.PointPush

variable (g : ℕ) (hg : 2 ≤ g) (o : Manifold.Orientation (𝓡 2) ↥(Surface.standard g))

/-- **On the closed surface of genus at least two.**  On the standard surface of genus `g ≥ 2`
the image of the class of the loop around the first hole is computed by an isotopy: there is a
smooth isotopy from the identity that drags the base point around a loop of that class; its end
is not isotopic to the identity relative to the base point; and every factor of the image sends
the class of a framed link to the class of its image under the end of the isotopy. -/
theorem exists_isotopy_surfaceGroupRep_standardLoopZero (r : ℕ)
    (A : {A : ℂˣ // IsPrimitiveRoot A (4 * r)}) :
    ∃ F : ℝ → ↥(Surface.standard g) ≃ₜ ↥(Surface.standard g),
      (∀ t, F t ∈ Surface.diffeoGroup o ∅) ∧ F 0 = 1 ∧
      ¬ Surface.SmoothIsotopicThrough (𝓡 2) (Surface.diffeoGroup o {standardBase g hg}) (F 1) 1 ∧
      ∀ L L' : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
          (punctured ({standardBase g hg} : Set ↥(Surface.standard g)) × ℝ),
        shadow L' = Prod.map (F 1) id '' shadow L →
        ∀ i, surfaceGroupRep o (standardBase g hg) r A
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (standardLoopZero g hg))) i
            (OperatorSpace.mk _ _ _ _ _ L) = OperatorSpace.mk _ _ _ _ _ L' := by
  obtain ⟨F, p, hF, hFs, hF0, hp, hpq⟩ := Surface.exists_isotopy_tracking o
    (standardLoopZero g hg) (fun _ => BoundarylessManifold.isInteriorPoint)
  refine ⟨F, hF, hF0,
    not_smoothIsotopicThrough_of_homotopic_standardLoopZero g hg o hFs hF0 hp hpq,
    fun L L' h i => ?_⟩
  rw [← Path.Homotopic.Quotient.eq.2 hpq]
  exact surfaceGroupRep_mk_of_isotopy o _ r A hF hFs hF0 hp h i

/-- **Level `2` on the closed surface of genus at least two: the space is not zero.**  At level
`2` the parameter is a primitive `8`-th root of unity and the base point has the one colour `0`.
On the standard surface of genus `g ≥ 2`, with any orientation, no class of the fundamental
group sends the class of the empty link to zero.  The thickened surface has a smooth injective
orientation-preserving map into `ℝ³`, a push of the surface along its normal lines, and the
coefficient of the empty link there is a functional that does not vanish on the class. -/
theorem surfaceGroupRep_standard_mk_empty_ne_zero
    (A : {A : ℂˣ // IsPrimitiveRoot A (4 * 2)})
    (γ : FundamentalGroup ↥(Surface.standard g) (standardBase g hg)) (i : Fin (2 - 1)) :
    surfaceGroupRep o (standardBase g hg) 2 A γ i (OperatorSpace.mk _ _ _ _ _ ∅) ≠ 0 := by
  have hA : ((A : ℂˣ) : ℂ) ^ 4 = -1 :=
    ((IsPrimitiveRoot.coe_units_iff.mpr A.2).pow (by norm_num) rfl).eq_neg_one_of_two_right
  have hi : (i : ℕ) = 0 := by
    have := i.2
    omega
  rw [surfaceGroupRep_mk_empty o (standardBase g hg) 2 A γ i]
  refine OperatorSpace.mk_empty_ne_zero_standard_of_even g o {standardBase g hg} hA 0 _
    fun _ _ => ?_
  rw [hi]
  exact ⟨0, rfl⟩

/-- **Level `2` on the closed surface of genus at least two: the dimension.**  `V_4` of every
closed surface with a point of colour `0` is a line, so its operators are the scalars: the space
on which the one factor acts has dimension `1`, and the representation is trivial. -/
theorem finrank_and_surfaceGroupRep_standard_level_two
    (A : {A : ℂˣ // IsPrimitiveRoot A (4 * 2)})
    (γ : FundamentalGroup ↥(Surface.standard g) (standardBase g hg)) :
    (∀ i : Fin (2 - 1), Module.finrank ℂ (OperatorSpace o {standardBase g hg} (A : ℂˣ) 0
      (fun _ => (i : ℕ))) = 1) ∧ surfaceGroupRep o (standardBase g hg) 2 A γ = 1 := by
  have hA : ((A : ℂˣ) : ℂ) ^ 4 = -1 :=
    ((IsPrimitiveRoot.coe_units_iff.mpr A.2).pow (by norm_num) rfl).eq_neg_one_of_two_right
  refine ⟨fun i => OperatorSpace.finrank_standard_of_pow_four g o 0 _ _ hA fun _ _ => ?_,
    funext fun i => LinearEquiv.toLinearMap_injective ?_⟩
  · have hi : (i : ℕ) = 0 := by
      have := i.2
      omega
    rw [hi]
    exact ⟨0, rfl⟩
  · exact OperatorSpace.eq_id_of_apply_mk_empty_of_pow_four o _ 0 _ hA _
      (surfaceGroupRep_mk_empty o (standardBase g hg) 2 A γ i)

/-- **Level `3` on the closed surface of genus at least two: the space is not zero.**  At level
`3` the parameter is a primitive twelfth root of unity and the base point has the colour `0` or
`1`.  On the standard surface of genus `g ≥ 2`, with any orientation, the factor of the colour
`0` of the image of a class does not send the class of the empty link to zero.  In the image of
the thickened surface in `ℝ³` the framed links are weighed by their numbers of components and
their self-linking numbers, and this weight vanishes on the radical and on the bands around a
marked point of the colour `0`, whatever the disc that the band bounds. -/
theorem surfaceGroupRep_standard_level_three_mk_empty_ne_zero
    (A : {A : ℂˣ // IsPrimitiveRoot A (4 * 3)})
    (γ : FundamentalGroup ↥(Surface.standard g) (standardBase g hg)) :
    surfaceGroupRep o (standardBase g hg) 3 A γ 0 (OperatorSpace.mk _ _ _ _ _ ∅) ≠ 0 := by
  have : IsEmpty ((𝓡 2).boundary ↥(Surface.standard g)) :=
    Set.isEmpty_coe_sort.2 (Surface.boundary_standard g)
  obtain ⟨j, hj, hinj, ho⟩ := exists_embedding_thickened_standard g o
  rw [surfaceGroupRep_mk_empty]
  exact OperatorSpace.mk_empty_ne_zero_of_pow_twelve A.2.pow_eq_one 0 _ (fun _ _ => rfl) hj hinj ho

/-- **Level `3` on the closed surface, by a value.**  On the standard surface of genus `g ≥ 2`
there are a closed disc around the base point, the image of the closed unit disc of `ℂ` under a
map `e`, and a framed link `K` that is the band of height `[-1, 1]` over its boundary circle, such
that at level `3`, at every primitive twelfth root of unity and for every class, the factor of
the colour `0` sends the class of the band to minus the class of the empty link, and this image
is not zero.  The sign is the scalar `-(A² + A⁻²) = -1` of a trivial loop at a primitive twelfth
root of unity; for the colours `1` and `2` the scalar would be `1` and `2`, and at a primitive
sixth root of unity the colour `0` would have the scalar `1`. -/
theorem exists_band_surfaceGroupRep_standard_level_three :
    ∃ (e : ℂ → ↥(Surface.standard g))
      (K : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
        (punctured ({standardBase g hg} : Set ↥(Surface.standard g)) × ℝ)),
      e 0 = standardBase g hg ∧ ContinuousOn e (Metric.closedBall 0 1) ∧
      Set.InjOn e (Metric.closedBall 0 1) ∧
      shadow K = (e '' Metric.sphere 0 1) ×ˢ Set.Icc (-1) 1 ∧
      ∀ (A : {A : ℂˣ // IsPrimitiveRoot A (4 * 3)})
        (γ : FundamentalGroup ↥(Surface.standard g) (standardBase g hg)),
        surfaceGroupRep o (standardBase g hg) 3 A γ 0 (OperatorSpace.mk _ _ _ _ _ K) =
            -OperatorSpace.mk _ _ _ _ _ ∅ ∧
          surfaceGroupRep o (standardBase g hg) 3 A γ 0 (OperatorSpace.mk _ _ _ _ _ K) ≠ 0 := by
  obtain ⟨e, K, he0, hec, hei, hK⟩ := exists_framedLink_band_around (standardBase g hg)
  refine ⟨e, K, he0, hec, hei, hK, fun A γ => ?_⟩
  have hempty : shadow (∅ : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (punctured ({standardBase g hg} : Set ↥(Surface.standard g)) × ℝ)) = ∅ := by
    simp [shadow, Skein.FramedLink.coe_empty]
  have hL : Disjoint (shadow (∅ : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (punctured ({standardBase g hg} : Set ↥(Surface.standard g)) × ℝ)))
      ((e '' Metric.closedBall 0 1) ×ˢ Set.univ) := by
    rw [hempty]
    exact Set.empty_disjoint _
  have hL' : shadow K = shadow (∅ : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (punctured ({standardBase g hg} : Set ↥(Surface.standard g)) × ℝ)) ∪
      (e '' Metric.sphere 0 1) ×ˢ Set.Icc (-1) 1 := by
    rw [hempty, hK, Set.empty_union]
  -- the scalar of the colour `0` at a primitive twelfth root of unity
  have hA : IsPrimitiveRoot ((A : ℂˣ) : ℂ) (4 * 3) := IsPrimitiveRoot.coe_units_iff.mpr A.2
  have hA0 : ((A : ℂˣ) : ℂ) ≠ 0 := (A : ℂˣ).ne_zero
  have h6 : ((A : ℂˣ) : ℂ) ^ 6 = -1 :=
    (hA.pow (by norm_num) (show 4 * 3 = 6 * 2 from rfl)).eq_neg_one_of_two_right
  have h4 : ((A : ℂˣ) : ℂ) ^ 4 ≠ 1 := hA.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have hinv : ((A : ℂˣ) : ℂ)⁻¹ = -((A : ℂˣ) : ℂ) ^ 5 := by
    apply mul_left_cancel₀ hA0
    rw [mul_inv_cancel₀ hA0]
    linear_combination h6
  have h8 : ((A : ℂˣ) : ℂ) ^ 8 + ((A : ℂˣ) : ℂ) ^ 4 + 1 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.2 h4)
    linear_combination (((A : ℂˣ) : ℂ) ^ 6 - 1) * h6
  have hpv : peripheralValue ((A : ℂˣ) : ℂ) ((0 : Fin (3 - 1)) : ℕ) = -1 := by
    unfold peripheralValue
    rw [hinv]
    simp only [Fin.val_zero, mul_zero, zero_add]
    linear_combination h8 - (((A : ℂˣ) : ℂ) ^ 2 + ((A : ℂˣ) : ℂ) ^ 4) * h6
  have hne := surfaceGroupRep_standard_level_three_mk_empty_ne_zero g hg o A γ
  have hval : surfaceGroupRep o (standardBase g hg) 3 A γ 0 (OperatorSpace.mk _ _ _ _ _ K) =
      -OperatorSpace.mk _ _ _ _ _ ∅ := by
    rw [mk_band_basePoint o _ (A : ℂˣ) _ he0 hec hei hL hL', map_smul, hpv, neg_one_smul,
      surfaceGroupRep_mk_empty]
  rw [surfaceGroupRep_mk_empty] at hne
  exact ⟨hval, hval ▸ neg_ne_zero.2 hne⟩

/-- **Level `3` on the closed surface of genus at least two: the dimension is at least `3`.**
For the orientation of the model, at every primitive twelfth root of unity the space on which
the factor of the colour `0` acts is finite-dimensional of dimension at least `3`: it is not the
line of the scalar endomorphisms. -/
theorem three_le_finrank_surfaceGroupRep_standard_level_three
    (A : {A : ℂˣ // IsPrimitiveRoot A (4 * 3)}) :
    Module.Finite ℂ (OperatorSpace (Surface.standardOrientation g) {standardBase g hg} (A : ℂˣ) 0
      (fun _ => ((0 : Fin (3 - 1)) : ℕ))) ∧
    3 ≤ Module.finrank ℂ (OperatorSpace (Surface.standardOrientation g) {standardBase g hg}
      (A : ℂˣ) 0 (fun _ => ((0 : Fin (3 - 1)) : ℕ))) :=
  ⟨OperatorSpace.finite_standard_of_isPrimitiveRoot g (Surface.standardOrientation g)
      (standardBase g hg) (show 0 < 3 by norm_num) A.2 0 fun _ => 0,
    three_le_finrank_standard_pointed hg A.2 0⟩

/-- **The factor of the colour `0` does not act on scalars alone.**  At level `3` on the standard
surface of genus `g ≥ 2` there are framed links `K₁` and `K₂`, bands round the second hole and
round the first two holes, such that for every class the images of the empty link, of `K₁` and of
`K₂` in this factor are linearly independent; so the image of `K₁` is no multiple of that of the
empty link. -/
theorem exists_linearIndependent_surfaceGroupRep_standard
    (A : {A : ℂˣ // IsPrimitiveRoot A (4 * 3)}) :
    ∃ K₁ K₂ : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
        (punctured ({standardBase g hg} : Set ↥(Surface.standard g)) × ℝ),
      ∀ γ : FundamentalGroup ↥(Surface.standard g) (standardBase g hg),
        LinearIndependent ℂ (surfaceGroupRep (Surface.standardOrientation g) (standardBase g hg)
          3 A γ 0 ∘ ![OperatorSpace.mk _ _ _ _ _ ∅, OperatorSpace.mk _ _ _ _ _ K₁,
            OperatorSpace.mk _ _ _ _ _ K₂]) ∧
        ∀ c : ℂ, surfaceGroupRep (Surface.standardOrientation g) (standardBase g hg) 3 A γ 0
            (OperatorSpace.mk _ _ _ _ _ K₁) ≠ c • OperatorSpace.mk _ _ _ _ _ ∅ := by
  obtain ⟨K₁, K₂, h⟩ :=
    linearIndependent_standard_pointed hg (Surface.StandardModel.planeProj_standardBase hg) A.2 0
  refine ⟨K₁, K₂, fun γ => ?_⟩
  have h' := h.map' (surfaceGroupRep (Surface.standardOrientation g) (standardBase g hg) 3 A γ
    0).toLinearMap (LinearEquiv.ker _)
  refine ⟨h', fun c hc => ?_⟩
  have h01 := Fintype.linearIndependent_iff.1 h' ![-c, 1, 0] ?_ 1
  · exact one_ne_zero h01
  · rw [Fin.sum_univ_three]
    show -c • surfaceGroupRep _ _ 3 A γ 0 (OperatorSpace.mk _ _ _ _ _ ∅) +
      (1 : ℂ) • surfaceGroupRep _ _ 3 A γ 0 (OperatorSpace.mk _ _ _ _ _ K₁) +
      (0 : ℂ) • surfaceGroupRep _ _ 3 A γ 0 (OperatorSpace.mk _ _ _ _ _ K₂) = 0
    rw [surfaceGroupRep_mk_empty, one_smul, zero_smul, add_zero, neg_smul]
    exact neg_add_eq_zero.2 hc.symm

end Closed

/-- On the torus every point push is trivial, and so is the quantum representation of its
fundamental group: the torus has Euler characteristic zero, outside the range of the source. -/
theorem surfaceGroupRep_torus (x₀ : Circle × Circle) (r : ℕ)
    (A : {A : ℂˣ // IsPrimitiveRoot A (4 * r)}) (γ : FundamentalGroup (Circle × Circle) x₀) :
    surfaceGroupRep Surface.torusOrientation x₀ r A γ = 1 := by
  funext i
  simp only [surfaceGroupRep, Surface.Mod.pointPush_torus]
  exact rep_one _

/-- **All operators of the torus.**  At level `3` the space of the torus has a basis of two
vectors, and the space on which the factor of the colour `0` acts is mapped onto the `2 × 2`
matrices, the endomorphisms of that space, the class of the empty link going to the identity: its
dimension is at least `4 = 2²`.  The radical does not leave the scalars alone. -/
theorem exists_surjective_surfaceGroupRep_torus_matrix
    (A : {A : ℂˣ // IsPrimitiveRoot A (4 * 3)}) :
    ∃ (x₀ : Circle × Circle) (Φ : OperatorSpace Surface.torusOrientation {x₀} (A : ℂˣ) 0
        (fun _ => ((0 : Fin (3 - 1)) : ℕ)) →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ),
      Function.Surjective Φ ∧
      (∀ γ : FundamentalGroup (Circle × Circle) x₀,
        Φ (surfaceGroupRep Surface.torusOrientation x₀ 3 A γ 0
          (OperatorSpace.mk _ _ _ _ _ ∅)) = 1) ∧
      4 ≤ Module.finrank ℂ (OperatorSpace Surface.torusOrientation {x₀} (A : ℂˣ) 0
        (fun _ => ((0 : Fin (3 - 1)) : ℕ))) := by
  obtain ⟨x₀, Φ, hΦ, hempty, hdim⟩ := OperatorSpace.exists_torus_forgetPoint A.2 0 0 0
  obtain ⟨Θ, hΘ, -⟩ := OperatorSpace.exists_linearEquiv_matrix_torus (A : ℂˣ)
    ((isPrimitiveRoot_twelve_iff_sq_add_sq (A : ℂˣ)).1 A.2) 0 0
  refine ⟨x₀, Θ.toLinearMap ∘ₗ Φ, Θ.surjective.comp hΦ, fun γ => ?_, hdim⟩
  rw [surfaceGroupRep_mk_empty]
  exact (congrArg Θ hempty).trans hΘ

section HoledTorus

open TorusPush

/-- **A point push that moves a class.**  On the torus with one hole, with the base point of
colour `1` at level `3` and at any primitive twelfth root of unity, the class of the loop that
runs once along the longitude sends the class of some band, the band over a meridian, to a
different class.  The end of the isotopy that drags the base point along the longitude changes
by one the linking of that band with a thin unknot through the hole, and the linking functional
of `ℝ³` changes sign. -/
theorem exists_surfaceGroupRep_holedTorus_apply_ne
    (A : {A : ℂˣ // IsPrimitiveRoot A (4 * 3)}) :
    ∃ L : Skein.FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
        (punctured ({basePoint} : Set holedTorus) × ℝ),
      surfaceGroupRep (Surface.torusOrientation.restrictOpens holedTorus) basePoint 3 A
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk longitude)) 1
          (OperatorSpace.mk _ _ _ _ _ L) ≠ OperatorSpace.mk _ _ _ _ _ L := by
  have h6 : ((A : ℂˣ) : ℂ) ^ 6 = -1 :=
    ((IsPrimitiveRoot.coe_units_iff.mpr A.2).pow (by norm_num)
      (show 4 * 3 = 6 * 2 from rfl)).eq_neg_one_of_two_right
  obtain ⟨L, L', hL', hne⟩ := exists_turned_bands h6
  refine ⟨L, fun h => hne ?_⟩
  rw [surfaceGroupRep_mk_of_isotopy (Surface.torusOrientation.restrictOpens holedTorus) basePoint
    3 A turnHomeo_mem_diffeoGroup contMDiff_turnHomeo turnHomeo_zero (q := longitude)
    (fun _ => rfl) hL' 1] at h
  exact h

/-- **The representation is not trivial.**  On the torus with one hole at level `3`, at every
primitive twelfth root of unity, the image of the loop once along the longitude is not the
identity, and its factor of the colour `1` is not. -/
theorem surfaceGroupRep_holedTorus_ne_one (A : {A : ℂˣ // IsPrimitiveRoot A (4 * 3)}) :
    surfaceGroupRep (Surface.torusOrientation.restrictOpens holedTorus) basePoint 3 A
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk longitude)) 1 ≠ 1 ∧
      surfaceGroupRep (Surface.torusOrientation.restrictOpens holedTorus) basePoint 3 A
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk longitude)) ≠ 1 := by
  obtain ⟨L, hL⟩ := exists_surfaceGroupRep_holedTorus_apply_ne A
  have h : surfaceGroupRep (Surface.torusOrientation.restrictOpens holedTorus) basePoint 3 A
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk longitude)) 1 ≠ 1 :=
    fun h => hL (by rw [h]; rfl)
  exact ⟨h, fun h' => h (by rw [h']; rfl)⟩

/-- **The space is not one of scalars.**  The operator space on which the factor of the colour
`1` acts on the torus with one hole at level `3` has classes that are no multiple of the class of
the empty link, since every multiple of that class is fixed by every class of the fundamental
group. -/
theorem exists_ne_smul_mk_empty_holedTorus (A : {A : ℂˣ // IsPrimitiveRoot A (4 * 3)}) :
    ∃ w : OperatorSpace (Surface.torusOrientation.restrictOpens holedTorus) {basePoint}
        (A : ℂˣ) 0 (fun _ => ((1 : Fin (3 - 1)) : ℕ)),
      ∀ a : ℂ, w ≠ a • OperatorSpace.mk _ _ _ _ _ ∅ := by
  obtain ⟨L, hL⟩ := exists_surfaceGroupRep_holedTorus_apply_ne A
  refine ⟨OperatorSpace.mk _ _ _ _ _ L, fun a ha => hL ?_⟩
  rw [ha, map_smul, surfaceGroupRep_mk_empty]

end HoledTorus

/-- **The radical is at work.**  At every level `r ≥ 1` and every primitive `4 r`-th root of
unity there is a point of the torus such that the skein module of the thickened torus minus this
point is infinite-dimensional and has a non-zero element that is zero in the space of every
factor; each of these spaces is finite-dimensional. -/
theorem exists_ne_zero_skein_mk_eq_zero_surfaceGroupRep_torus (r : ℕ) (hr : 0 < r)
    (A : {A : ℂˣ // IsPrimitiveRoot A (4 * r)}) :
    ∃ x₀ : Circle × Circle,
      ¬ Module.Finite ℂ (Skein.SkeinModule (Skein.thickenedOrientation
        (Surface.torusOrientation.restrictOpens (punctured ({x₀} : Set (Circle × Circle))))) ℂ
          (A : ℂˣ)) ∧
      (∀ i : Fin (r - 1), Module.Finite ℂ (OperatorSpace Surface.torusOrientation
        ({x₀} : Set (Circle × Circle)) (A : ℂˣ) 0 (fun _ => (i : ℕ)))) ∧
      ∃ x : Skein.SkeinModule (Skein.thickenedOrientation
          (Surface.torusOrientation.restrictOpens (punctured ({x₀} : Set (Circle × Circle))))) ℂ
            (A : ℂˣ),
        x ≠ 0 ∧ ∀ i : Fin (r - 1), (Submodule.Quotient.mk x : OperatorSpace
          Surface.torusOrientation ({x₀} : Set (Circle × Circle)) (A : ℂˣ) 0
            (fun _ => (i : ℕ))) = 0 := by
  obtain ⟨x₀, hx₀⟩ := exists_notMem_torusCurve_one_zero
  obtain ⟨x, hx, -, h0⟩ := exists_ne_zero_mem_radical_punctured_torus hx₀ (A : ℂˣ) hr
    ((IsPrimitiveRoot.coe_units_iff.2 A.2).pow (by omega) rfl)
  exact ⟨x₀, not_finite_skeinModule_punctured_torus hx₀ _,
    fun i => finite_operatorSpace_surfaceGroupRep Surface.torusOrientation x₀ r A
      (by rw [Module.finrank_prod, finrank_euclideanSpace_fin]) Surface.isOfType_torus i,
    x, hx, fun i => h0 0 _⟩

/-- **The scalars of the two colours of level `3`, by their values.**  On the plane with the
origin as base point there is a band over the unit circle around it which, at every primitive
twelfth root of unity and for every class, the factor of the colour `0` sends to minus the class
of the empty link and the factor of the colour `1` to the class of the empty link, neither image
being zero: the scalars `-(A² + A⁻²) = -1` and `-(A⁴ + A⁻⁴) = 1` of the two colours. -/
theorem exists_band_surfaceGroupRep_plane_level_three
    (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ) :
    ∃ K : Skein.FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (punctured ({0} : Set ℂ) × ℝ),
      shadow K = Metric.sphere 0 1 ×ˢ Set.Icc (-1) 1 ∧
      ∀ (A : {A : ℂˣ // IsPrimitiveRoot A (4 * 3)}) (γ : FundamentalGroup ℂ 0),
        (ColouredClass.image (surfaceGroupRep o 0 3 A γ 0) (.of o 0 (A : ℂˣ) 0 K) =
            -(ColouredClass.of o 0 (A : ℂˣ) 0 ∅).val ∧
          ColouredClass.image (surfaceGroupRep o 0 3 A γ 0) (.of o 0 (A : ℂˣ) 0 K) ≠ 0) ∧
        ColouredClass.image (surfaceGroupRep o 0 3 A γ 1) (.of o 0 (A : ℂˣ) 1 K) =
            (ColouredClass.of o 0 (A : ℂˣ) 1 ∅).val ∧
          ColouredClass.image (surfaceGroupRep o 0 3 A γ 1) (.of o 0 (A : ℂˣ) 1 K) ≠ 0 := by
  obtain ⟨K, hK⟩ := exists_framedLink_unitCircle (punctured ({0} : Set ℂ)) fun z hz => by
    have hz0 : z ≠ 0 := by
      rintro rfl
      simp at hz
    simpa [mem_punctured] using hz0
  refine ⟨K, hK, fun A γ => ?_⟩
  have hA : IsPrimitiveRoot ((A : ℂˣ) : ℂ) (4 * 3) := IsPrimitiveRoot.coe_units_iff.mpr A.2
  have h6 : ((A : ℂˣ) : ℂ) ^ 6 = -1 :=
    (hA.pow (by norm_num) (show 4 * 3 = 6 * 2 from rfl)).eq_neg_one_of_two_right
  have h4 : ((A : ℂˣ) : ℂ) ^ 4 ≠ 1 := hA.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have hinv : ((A : ℂˣ) : ℂ)⁻¹ = -((A : ℂˣ) : ℂ) ^ 5 := by
    apply mul_left_cancel₀ (A : ℂˣ).ne_zero
    rw [mul_inv_cancel₀ (A : ℂˣ).ne_zero]
    linear_combination h6
  have h8 : ((A : ℂˣ) : ℂ) ^ 8 + ((A : ℂˣ) : ℂ) ^ 4 + 1 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.2 h4)
    linear_combination (((A : ℂˣ) : ℂ) ^ 6 - 1) * h6
  have hzero : peripheralValue ((A : ℂˣ) : ℂ) 0 = -1 := by
    unfold peripheralValue
    rw [hinv]
    linear_combination h8 - (((A : ℂˣ) : ℂ) ^ 4 + ((A : ℂˣ) : ℂ) ^ 2) * h6
  have hone : peripheralValue ((A : ℂˣ) : ℂ) 1 = 1 := by
    unfold peripheralValue
    rw [hinv]
    linear_combination -h8 -
      (((A : ℂˣ) : ℂ) ^ 14 - ((A : ℂˣ) : ℂ) ^ 8) * h6
  have hempty : shadow (∅ : Skein.FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ))
      (punctured ({0} : Set ℂ) × ℝ)) = ∅ := by
    simp [shadow, Skein.FramedLink.coe_empty]
  have hband : ∀ n : ℕ, OperatorSpace.mk o {0} (A : ℂˣ) 0 (fun _ => n) K =
      peripheralValue ((A : ℂˣ) : ℂ) n • OperatorSpace.mk o {0} (A : ℂˣ) 0 (fun _ => n) ∅ :=
    fun n => mk_band_basePoint o 0 (A : ℂˣ) n (e := id) rfl continuousOn_id (Set.injOn_id _)
      (by rw [hempty]; exact Set.empty_disjoint _)
      (by rw [hempty, Set.image_id, Set.empty_union]; exact hK)
  have hne₀ : OperatorSpace.mk o {0} (A : ℂˣ) 0 (fun _ => ((0 : Fin (3 - 1)) : ℕ)) ∅ ≠ 0 := by
    obtain ⟨j, hj, hinj, ho⟩ := exists_embedding_thickened_plane Complex.finrank_real_complex o
    have : IsEmpty (𝓘(ℝ, ℂ).boundary ℂ) :=
      Set.isEmpty_coe_sort.2 ModelWithCorners.Boundaryless.boundary_eq_empty
    exact OperatorSpace.mk_empty_ne_zero_of_pow_twelve A.2.pow_eq_one 0 _ (fun _ _ => rfl) hj
      hinj ho
  have hne₁ : OperatorSpace.mk o {0} (A : ℂˣ) 0 (fun _ => ((1 : Fin (3 - 1)) : ℕ)) ∅ ≠ 0 :=
    OperatorSpace.mk_empty_ne_zero_plane_of_colour_one o h6 0 _ rfl
  have hfix := surfaceGroupRep_mk_empty o 0 3 A γ
  have hval₀ : surfaceGroupRep o 0 3 A γ 0 (OperatorSpace.mk _ _ _ _ _ K) =
      -OperatorSpace.mk _ _ _ _ _ ∅ := by
    rw [hband, map_smul, hfix, show ((0 : Fin (3 - 1)) : ℕ) = 0 from rfl, hzero, neg_one_smul]
  have hval₁ : surfaceGroupRep o 0 3 A γ 1 (OperatorSpace.mk _ _ _ _ _ K) =
      OperatorSpace.mk _ _ _ _ _ ∅ := by
    rw [hband, map_smul, hfix, show ((1 : Fin (3 - 1)) : ℕ) = 1 from rfl, hone, one_smul]
  exact ⟨⟨hval₀, fun h => hne₀ (neg_eq_zero.1 (hval₀.symm.trans h))⟩, hval₁,
    fun h => hne₁ (hval₁.symm.trans h)⟩

section Sphere

open Surface

/-- The map of the closed unit disc of `ℂ` onto the hemisphere of the sign `s` of the unit
sphere, `z ↦ (re z, im z, s √(1 - ‖z‖²))`, continued by the pole outside the disc. -/
noncomputable def hemisphere (s : ℝ) (hs : s ^ 2 = 1) (z : ℂ) : ↥(standard 0) :=
  if h : ‖z‖ ≤ 1 then ⟨point₃ z.re z.im (s * Real.sqrt (1 - ‖z‖ ^ 2)),
    point₃_mem_standard_zero (by
      have h1 : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        ring
      have h2 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      rw [h1, mul_pow, hs, one_mul, Real.sq_sqrt h2]
      ring)⟩
  else ⟨point₃ 0 0 1, point₃_mem_standard_zero (by norm_num)⟩

/-- The coordinates of the hemisphere. -/
theorem coe_hemisphere {s : ℝ} (hs : s ^ 2 = 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (hemisphere s hs z : EuclideanSpace ℝ (Fin 3)) =
      point₃ z.re z.im (s * Real.sqrt (1 - ‖z‖ ^ 2)) := by
  rw [hemisphere, dif_pos hz]

/-- The hemisphere is continuous on the closed disc. -/
theorem continuousOn_hemisphere {s : ℝ} (hs : s ^ 2 = 1) :
    ContinuousOn (hemisphere s hs) (Metric.closedBall 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict, Topology.IsInducing.subtypeVal.continuous_iff]
  have h3 : Continuous fun z : Metric.closedBall (0 : ℂ) 1 =>
      s * Real.sqrt (1 - ‖(z : ℂ)‖ ^ 2) :=
    continuous_const.mul (Real.continuous_sqrt.comp
      (continuous_const.sub (continuous_subtype_val.norm.pow 2)))
  exact (continuous_point₃ (Complex.continuous_re.comp continuous_subtype_val)
    (Complex.continuous_im.comp continuous_subtype_val) h3).congr fun z =>
      (coe_hemisphere hs (mem_closedBall_zero_iff.1 z.2)).symm

/-- The hemisphere is injective on the closed disc. -/
theorem injOn_hemisphere {s : ℝ} (hs : s ^ 2 = 1) :
    Set.InjOn (hemisphere s hs) (Metric.closedBall 0 1) := by
  intro z hz w hw h
  have h' := congrArg Subtype.val h
  rw [coe_hemisphere hs (mem_closedBall_zero_iff.1 hz),
    coe_hemisphere hs (mem_closedBall_zero_iff.1 hw)] at h'
  apply Complex.ext
  · simpa using congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) h'
  · simpa using congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) h'

/-- **The identity operator of the sphere with one point of colour `1` is zero.**  The band over
the equator bounds the hemisphere with the marked point, and so has the scalar `1` of the colour
`1` at level `3`, and the other hemisphere, and so has the scalar `-1` of a trivial component.
Hence the class of the empty link is zero in that factor, as the identity of the zero space that
the theory assigns to the sphere with one point of a colour other than `0` must be. -/
theorem surfaceGroupRep_sphere_level_three_mk_empty_eq_zero
    (o : Manifold.Orientation (𝓡 2) ↥(standard 0))
    (A : {A : ℂˣ // IsPrimitiveRoot A (4 * 3)})
    (γ : FundamentalGroup ↥(standard 0) (hemisphere (-1) (by norm_num) 0)) :
    surfaceGroupRep o (hemisphere (-1) (by norm_num) 0) 3 A γ 1
        (OperatorSpace.mk _ _ _ _ _ ∅) = 0 := by
  set x₀ := hemisphere (-1) (by norm_num) 0 with hx₀
  set e : ℂ → ↥(standard 0) := hemisphere (-1) (by norm_num)
  set e' : ℂ → ↥(standard 0) := hemisphere 1 (by norm_num)
  have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) 1, e z = e' z := by
    intro z hz
    have h1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
    apply Subtype.ext
    rw [coe_hemisphere _ h1.le, coe_hemisphere _ h1.le, h1]
    simp
  -- the equator
  have hcurve : ∀ t, Skein.CircleBand.curve t ∈ Metric.sphere (0 : ℂ) 1 := fun t =>
    mem_sphere_zero_iff_norm.2 (Skein.CircleBand.norm_curve t)
  let γ₀ : ℝ → ↥(standard 0) := fun t => e (Skein.CircleBand.curve t)
  have hval : (fun t => (γ₀ t : EuclideanSpace ℝ (Fin 3))) =
      fun t => point₃ (Skein.CircleBand.curve t).re (Skein.CircleBand.curve t).im 0 := by
    funext t
    rw [coe_hemisphere _ (Skein.CircleBand.norm_curve t).le, Skein.CircleBand.norm_curve t]
    simp
  have hsm : ContDiff ℝ ∞ fun t => (γ₀ t : EuclideanSpace ℝ (Fin 3)) := by
    rw [hval, contDiff_piLp]
    intro k
    fin_cases k
    · exact Complex.reCLM.contDiff.comp Skein.CircleBand.contDiff_curve
    · exact Complex.imCLM.contDiff.comp Skein.CircleBand.contDiff_curve
    · simpa using contDiff_const
  have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ₀ :=
    contMDiff_standard_of_comp_val 0 (contMDiff_iff_contDiff.2 hsm)
  let proj : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (EuclideanSpace.proj 0) +
      (Complex.I • Complex.ofRealCLM.comp (EuclideanSpace.proj 1))
  have hproj : ∀ t, proj (γ₀ t : EuclideanSpace ℝ (Fin 3)) = Skein.CircleBand.curve t := fun t => by
    rw [congrFun hval t]
    apply Complex.ext <;> simp [proj]
  have himm : ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ₀ t ≠ 0 := by
    intro t h0
    apply Skein.CircleBand.mfderiv_curve_ne_zero t
    have hcomp : Skein.CircleBand.curve =
        (proj ∘ (Subtype.val : ↥(standard 0) → EuclideanSpace ℝ (Fin 3))) ∘ γ₀ :=
      funext fun s => (hproj s).symm
    rw [hcomp, mfderiv_comp t
      ((proj.contDiff (n := ∞)).contMDiff.comp (contMDiff_standard_val 0)
        |>.mdifferentiableAt (by simp)) (hγ.mdifferentiableAt (by simp)), h0]
    exact ContinuousLinearMap.comp_zero _
  have hinj : ∀ t t', γ₀ t = γ₀ t' → ∃ k : ℤ, t' = t + k := fun t t' h => by
    apply Skein.CircleBand.curve_eq_imp
    rw [← hproj t, ← hproj t', h]
  have hx : (x₀ : EuclideanSpace ℝ (Fin 3)) 2 = -1 := by
    rw [hx₀, coe_hemisphere _ (by simp)]
    simp
  have hP : ∀ t, γ₀ t ∈ punctured ({x₀} : Set ↥(standard 0)) := fun t => by
    rw [mem_punctured, closure_singleton, Set.mem_singleton_iff]
    intro h
    have h2 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) (congrFun hval t)
    simp only [h, hx] at h2
    norm_num at h2
  obtain ⟨K, hK⟩ := exists_framedLink_shadow_eq_prod_Icc (P := ({x₀} : Set ↥(standard 0))) hγ
    (fun t => congrArg e (Skein.CircleBand.periodic_curve t)) himm hinj
    (fun t => BoundarylessManifold.isInteriorPoint) hP (a := -1) (b := 1) (by norm_num)
  have hrange : Set.range γ₀ = e '' Metric.sphere 0 1 := by
    change Set.range (e ∘ Skein.CircleBand.curve) = _
    rw [Set.range_comp, Skein.CircleBand.range_curve]
    congr 1
    ext z
    simp
  rw [hrange] at hK
  have hempty : shadow (∅ : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (punctured ({x₀} : Set ↥(standard 0)) × ℝ)) = ∅ := by
    simp [shadow, Skein.FramedLink.coe_empty]
  have hdisj : Disjoint (e' '' Metric.closedBall 0 1) (closure ({x₀} : Set ↥(standard 0))) := by
    rw [closure_singleton, Set.disjoint_singleton_right]
    rintro ⟨z, hz, h⟩
    have h2 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) (congrArg Subtype.val h)
    rw [coe_hemisphere _ (mem_closedBall_zero_iff.1 hz)] at h2
    simp only [hx] at h2
    have := Real.sqrt_nonneg (1 - ‖z‖ ^ 2)
    simp at h2
    linarith
  -- the two values of the band
  have hA : IsPrimitiveRoot ((A : ℂˣ) : ℂ) (4 * 3) := IsPrimitiveRoot.coe_units_iff.mpr A.2
  have h12 : (A : ℂˣ) ^ 12 = 1 := A.2.pow_eq_one
  have hmarked := mk_band_basePoint o x₀ (A : ℂˣ) 1 (e := e) (L' := K) rfl
    (continuousOn_hemisphere _) (injOn_hemisphere _)
    (by rw [hempty]; exact Set.empty_disjoint _) (by rw [hempty, hK, Set.empty_union])
  have hfree := OperatorSpace.mk_band_disc_of_pow_twelve o h12 0
    (fun _ => ((1 : Fin (3 - 1)) : ℕ)) (L' := K) (e := e')
    (continuousOn_hemisphere _) (injOn_hemisphere _) hdisj
    (by rw [hempty]; exact Set.empty_disjoint _)
    (by rw [hempty, hK, Set.empty_union, Set.image_congr hsphere])
  have hA0 : ((A : ℂˣ) : ℂ) ≠ 0 := (A : ℂˣ).ne_zero
  have h6 : ((A : ℂˣ) : ℂ) ^ 6 = -1 :=
    (hA.pow (by norm_num) (show 4 * 3 = 6 * 2 from rfl)).eq_neg_one_of_two_right
  have h4 : ((A : ℂˣ) : ℂ) ^ 4 ≠ 1 := hA.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have hinv : ((A : ℂˣ) : ℂ)⁻¹ = -((A : ℂˣ) : ℂ) ^ 5 := by
    apply mul_left_cancel₀ hA0
    rw [mul_inv_cancel₀ hA0]
    linear_combination h6
  have h8 : ((A : ℂˣ) : ℂ) ^ 8 + ((A : ℂˣ) : ℂ) ^ 4 + 1 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.2 h4)
    linear_combination (((A : ℂˣ) : ℂ) ^ 6 - 1) * h6
  have hone : peripheralValue ((A : ℂˣ) : ℂ) 1 = 1 := by
    unfold peripheralValue
    rw [hinv]
    linear_combination -h8 -
      (((A : ℂˣ) : ℂ) ^ 14 - ((A : ℂˣ) : ℂ) ^ 8) * h6
  have htriv : ((A : ℂˣ) : ℂ) * ((A : ℂˣ) : ℂ) +
      ((((A : ℂˣ))⁻¹ : ℂˣ) : ℂ) * ((((A : ℂˣ))⁻¹ : ℂˣ) : ℂ) = 1 := by
    rw [Units.val_inv_eq_inv_val, hinv]
    linear_combination -h8 + (((A : ℂˣ) : ℂ) ^ 4 + ((A : ℂˣ) : ℂ) ^ 2) * h6
  have hzero : OperatorSpace.mk o ({x₀} : Set ↥(standard 0)) (A : ℂˣ) 0
      (fun _ => ((1 : Fin (3 - 1)) : ℕ)) ∅ = 0 := by
    rw [htriv, one_smul] at hfree
    simp only [Fin.val_one, hone, one_smul] at hmarked hfree ⊢
    have h2 := hmarked.symm.trans hfree
    rw [eq_neg_iff_add_eq_zero, ← two_smul ℂ] at h2
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  rw [hzero, map_zero]

/-- **The spaces of the sphere are those of `End V_6(S², n)`.**  At level `3` on the sphere
with one point, the factor of the colour `0` acts on a line, the endomorphisms of a line, and
the factor of the colour `1` on the zero space: their dimensions are `1` and `0`, the squares of
the dimensions that the theory gives the sphere with one point of these colours. -/
theorem finrank_surfaceGroupRep_sphere_level_three
    (o : Manifold.Orientation (𝓡 2) ↥(standard 0))
    (A : {A : ℂˣ // IsPrimitiveRoot A (4 * 3)}) :
    Module.finrank ℂ (OperatorSpace o {hemisphere (-1) (by norm_num) 0} (A : ℂˣ) 0
        (fun _ => ((0 : Fin (3 - 1)) : ℕ))) = 1 ∧
      Module.finrank ℂ (OperatorSpace o {hemisphere (-1) (by norm_num) 0} (A : ℂˣ) 0
        (fun _ => ((1 : Fin (3 - 1)) : ℕ))) = 0 := by
  have hx : (hemisphere (-1) (by norm_num) 0 : EuclideanSpace ℝ (Fin 3)) = point₃ 0 0 (-1) := by
    rw [coe_hemisphere _ (by simp)]
    simp
  constructor
  · have : IsEmpty ((𝓡 2).boundary ↥(standard 0)) :=
      Set.isEmpty_coe_sort.2 (boundary_standard 0)
    obtain ⟨j, hj, hinj, ho⟩ := exists_embedding_thickened_standard 0 o
    exact finrank_eq_one _
      (OperatorSpace.mk_empty_ne_zero_of_pow_twelve A.2.pow_eq_one 0 _ (fun _ _ => rfl) hj hinj ho)
      (OperatorSpace.exists_smul_mk_empty_sphere_point o hx _ _ _)
  · have h0 := surfaceGroupRep_sphere_level_three_mk_empty_eq_zero o A 1
    rw [surfaceGroupRep_mk_empty] at h0
    have : Subsingleton (OperatorSpace o {hemisphere (-1) (by norm_num) 0} (A : ℂˣ) 0
        (fun _ => ((1 : Fin (3 - 1)) : ℕ))) := by
      refine ⟨fun x y => ?_⟩
      obtain ⟨a, rfl⟩ := OperatorSpace.exists_smul_mk_empty_sphere_point o hx _ _ _ x
      obtain ⟨b, rfl⟩ := OperatorSpace.exists_smul_mk_empty_sphere_point o hx _ _ _ y
      rw [h0, smul_zero, smul_zero]
    exact Module.finrank_zero_of_subsingleton

end Sphere

end QuantumRep.SurfaceGroupSanity
