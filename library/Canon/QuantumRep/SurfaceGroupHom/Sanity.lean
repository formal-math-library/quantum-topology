/-
Tests for the quantum representation of a surface group as a homomorphism.
-/
import Canon.QuantumRep.SurfaceGroupHom
import Canon.QuantumRep.SurfaceGroup.Sanity
import Canon.Lemmas.QuantumRep.StandardLine

/-!
# Tests for `QuantumRep.surfaceGroupHom`

* The level `2`, where the vector spaces of the theory are lines: the homomorphism is trivial
  on every surface (`surfaceGroupHom_level_two`), and on the standard closed surface of genus
  `g` each of its operators has a range of dimension `1`, so the space on which it acts is a
  line and not zero (`finrank_range_surfaceGroupHom_standard_level_two`).
* On the standard closed surface of genus `g ≥ 2` at level `3`, the factor of the colour `0`
  sends a band around the base point to minus the class of the empty link, which is not zero
  (`exists_band_surfaceGroupHom_standard_level_three`); on the plane at level `2` the band
  around the base point is zero, as for the colour `0` (`surfaceGroupHom_plane_unitCircle`).
* The value on classes of framed links, by an isotopy dragging the base point around a loop
  (`surfaceGroupHom_mk_of_isotopy`); on the standard closed surface of genus `g ≥ 2` such an
  isotopy exists for the loop around the first hole, and its end is not isotopic to the identity
  relative to the base point (`exists_isotopy_surfaceGroupHom_standardLoopZero`).
* On the torus with one hole at level `3` the loop once along the longitude is not in the kernel
  of the factor of the colour `1` (`surfaceGroupHom_holedTorus_ne_one`).
* The link with `QuantumRep.surfaceGroupRep`, which gives the same operators class by class
  (`surfaceGroupHom_apply`), and the form of the definition in the source: the factor at a colour
  is the restriction along the point-pushing homomorphism of the quantum representation of the
  mapping class group of the surface with one marked point of that colour
  (`eval_comp_surfaceGroupHom`).
* The level and the colours: at a primitive `4 r`-th root of unity the `r - 1` factors belong to
  the colours `0, …, r - 2` and are told apart by the scalars of their colours
  (`injective_peripheralValue_surfaceGroupHom`, `image_baseColour_surfaceGroupHom`); at level
  `3` on the surface of genus two the parameters are the primitive twelfth roots of unity and
  the colours are `0` and `1` (`rootOrder_surfaceGroupHom_level_three`,
  `image_baseColour_surfaceGroupHom_genus_two`).
* Being a homomorphism: powers and conjugates (`surfaceGroupHom_zpow`,
  `isOfFinOrder_surfaceGroupHom_conj_iff`); the classes with an image of finite order are closed
  under powers (`isOfFinOrder_surfaceGroupHom_zpow`).
* The operators of a factor are more than scalars: on the closed surface of genus at least two
  the factor of the colour `0` at level `3` acts on at least three independent classes
  (`exists_linearIndependent_surfaceGroupHom_standard`), and on the torus its space maps onto all
  `2 × 2` matrices (`exists_surjective_surfaceGroupHom_torus_matrix`).
* The factor of index `i` is that of the colour `i` (`baseColour_surfaceGroupHom`,
  `baseColour_surfaceGroupHom_genus_two`): on the plane at level `3` the band around the base point
  is minus the empty link in the factor of index `0` and the empty link in that of index `1`
  (`exists_band_surfaceGroupHom_plane_level_three`).
* Outside the surfaces, in a dimension other than two, the homomorphism is trivial
  (`surfaceGroupHom_eq_one_of_finrank_ne_two`).
* Where there is nothing to represent: on the torus the homomorphism is trivial
  (`ker_surfaceGroupHom_torus`); for `r ≤ 1` there is no colour and every image has finite order
  (`isOfFinOrder_surfaceGroupHom_of_le_one`).
-/

namespace QuantumRep.SurfaceGroupHomSanity

open scoped Manifold ContDiff
open QuantumRep.SurfaceGroupSanity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace H S] [IsManifold I ∞ S]
  [BoundarylessManifold I S]
  (o : Manifold.Orientation I S) (x₀ : S) (r : ℕ) (A : {A : ℂˣ // IsPrimitiveRoot A (4 * r)})

/-- The colour of the base point in the operator space on which an automorphism acts. -/
def baseColour {o : Manifold.Orientation I S} {x₀ : S} {A : ℂˣ} {n : ℕ}
    (_ : OperatorSpace o {x₀} A 0 (fun _ => n) ≃ₗ[ℂ] OperatorSpace o {x₀} A 0 (fun _ => n)) : ℕ :=
  n

/-- The root of unity `exp (2 π i / n)` among the units of `ℂ`, a primitive `n`-th root of unity
for `n ≠ 0`. -/
noncomputable def expRoot (n : ℕ) [NeZero n] : {A : ℂˣ // IsPrimitiveRoot A n} :=
  ⟨Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / n)) (Complex.exp_ne_zero _),
    IsPrimitiveRoot.coe_units_iff.mp (Complex.isPrimitiveRoot_exp n (NeZero.ne n))⟩

/-- **The level `2`.**  On every surface, for every base point, the homomorphism at `r = 2` is
trivial: the operator space of its one factor, of the colour `0`, is spanned by the class of the
empty link, which every class of the fundamental group fixes.  In the source the vector space of
the level `2` is a line, whose projective automorphisms are trivial. -/
theorem surfaceGroupHom_level_two (A : {A : ℂˣ // IsPrimitiveRoot A (4 * 2)})
    (γ : FundamentalGroup S x₀) (i : Fin (2 - 1)) : surfaceGroupHom o x₀ 2 A γ i = 1 := by
  have hA : ((A : ℂˣ) : ℂ) ^ 4 = -1 :=
    ((IsPrimitiveRoot.coe_units_iff.2 A.2).pow (by norm_num) rfl).eq_neg_one_of_two_right
  refine LinearEquiv.ext fun w => ?_
  obtain ⟨a, rfl⟩ := OperatorSpace.exists_eq_smul_mk_empty_of_pow_four o {x₀} 0
    (fun _ => (i : ℕ)) hA w
  rw [map_smul]
  exact congrArg (a • ·) (surfaceGroupRep_mk_empty o x₀ 2 A γ i)

/-- **The dimension at level `2`.**  On the standard closed surface of genus `g`, for every base
point, every operator of the homomorphism at `r = 2` (one factor, of the colour `0`, at a
primitive eighth root of unity) has a range of dimension exactly `1`: the operator space of the
surface with a marked point of colour `0` is a line there, whatever the genus, and not the zero
space. -/
theorem finrank_range_surfaceGroupHom_standard_level_two (g : ℕ)
    (o : Manifold.Orientation (𝓡 2) ↥(Surface.standard g)) (x₀ : ↥(Surface.standard g))
    (A : {A : ℂˣ // IsPrimitiveRoot A (4 * 2)})
    (γ : FundamentalGroup ↥(Surface.standard g) x₀) (i : Fin (2 - 1)) :
    Module.finrank ℂ (LinearMap.range (surfaceGroupHom o x₀ 2 A γ i).toLinearMap) = 1 := by
  have hA : ((A : ℂˣ) : ℂ) ^ 4 = -1 :=
    ((IsPrimitiveRoot.coe_units_iff.2 A.2).pow (by norm_num) rfl).eq_neg_one_of_two_right
  rw [LinearEquiv.range, finrank_top]
  refine OperatorSpace.finrank_standard_of_pow_four g o 0 (fun _ => (i : ℕ)) {x₀} hA ?_
  intro p _
  have hi : (i : ℕ) = 0 := by omega
  show Even (i : ℕ)
  rw [hi]
  exact Even.zero

/-- **On the closed surface of genus at least two, at level `3`.**  On the standard surface of
genus `g ≥ 2` there is a band `K` around the base point which the factor of the colour `0`, at
every primitive twelfth root of unity and for every class, sends to minus the class of the empty
link, and this image is not zero. -/
theorem exists_band_surfaceGroupHom_standard_level_three (g : ℕ) (hg : 2 ≤ g)
    (o : Manifold.Orientation (𝓡 2) ↥(Surface.standard g)) :
    ∃ K : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
        (punctured ({Surface.PointPush.standardBase g hg} : Set ↥(Surface.standard g)) × ℝ),
      ∀ (A : {A : ℂˣ // IsPrimitiveRoot A (4 * 3)})
        (γ : FundamentalGroup ↥(Surface.standard g) (Surface.PointPush.standardBase g hg)),
        surfaceGroupHom o (Surface.PointPush.standardBase g hg) 3 A γ 0
            (OperatorSpace.mk _ _ _ _ _ K) = -OperatorSpace.mk _ _ _ _ _ ∅ ∧
          surfaceGroupHom o (Surface.PointPush.standardBase g hg) 3 A γ 0
            (OperatorSpace.mk _ _ _ _ _ K) ≠ 0 := by
  obtain ⟨e, K, -, -, -, -, h⟩ := exists_band_surfaceGroupRep_standard_level_three g hg o
  exact ⟨K, h⟩

/-- **On the closed surface of genus at least two, a loop that is pushed.**  On the standard
surface of genus `g ≥ 2` the image of the class of the loop around the first hole is computed by
an isotopy: there is a smooth isotopy from the identity that drags the base point around a loop
of that class; its end is not isotopic to the identity relative to the base point; and every
factor of the image sends the class of a framed link to the class of its image under the end of
the isotopy. -/
theorem exists_isotopy_surfaceGroupHom_standardLoopZero (g : ℕ) (hg : 2 ≤ g)
    (o : Manifold.Orientation (𝓡 2) ↥(Surface.standard g)) (r : ℕ)
    (A : {A : ℂˣ // IsPrimitiveRoot A (4 * r)}) :
    ∃ F : ℝ → ↥(Surface.standard g) ≃ₜ ↥(Surface.standard g),
      (∀ t, F t ∈ Surface.diffeoGroup o ∅) ∧ F 0 = 1 ∧
      ¬ Surface.SmoothIsotopicThrough (𝓡 2)
        (Surface.diffeoGroup o {Surface.PointPush.standardBase g hg}) (F 1) 1 ∧
      ∀ L L' : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
          (punctured ({Surface.PointPush.standardBase g hg} : Set ↥(Surface.standard g)) × ℝ),
        shadow L' = Prod.map (F 1) id '' shadow L →
        ∀ i, surfaceGroupHom o (Surface.PointPush.standardBase g hg) r A
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
            (Surface.PointPush.standardLoopZero g hg))) i
            (OperatorSpace.mk _ _ _ _ _ L) = OperatorSpace.mk _ _ _ _ _ L' :=
  exists_isotopy_surfaceGroupRep_standardLoopZero g hg o r A

/-- **Level `2` on the plane.**  At level `2` there is one factor, of the colour `0`: it sends
the band over the unit circle around the base point to zero, the value of a trivial loop at a
primitive eighth root of unity, and does not send the class of the empty link to zero. -/
theorem surfaceGroupHom_plane_unitCircle (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ)
    (A : {A : ℂˣ // IsPrimitiveRoot A (4 * 2)}) (γ : FundamentalGroup ℂ 0) (i : Fin (2 - 1))
    {K : Skein.FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (punctured ({0} : Set ℂ) × ℝ)}
    (hK : shadow K = Metric.sphere 0 1 ×ˢ Set.Icc (-1) 1) :
    surfaceGroupHom o 0 2 A γ i (OperatorSpace.mk _ _ _ _ _ K) = 0 ∧
      surfaceGroupHom o 0 2 A γ i (OperatorSpace.mk _ _ _ _ _ ∅) ≠ 0 :=
  surfaceGroupRep_plane_unitCircle o A γ i hK

/-- **The colours by their scalars.**  On the plane at level `3`, for every primitive twelfth root
of unity, a band around the base point is minus the class of the empty link in the factor of
index `0`, the scalar of the colour `0`, and the class of the empty link in the factor of index
`1`, the scalar of the colour `1`; neither is zero. -/
theorem exists_band_surfaceGroupHom_plane_level_three
    (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ) :
    ∃ K : Skein.FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (punctured ({0} : Set ℂ) × ℝ),
      shadow K = Metric.sphere 0 1 ×ˢ Set.Icc (-1) 1 ∧
      ∀ (A : {A : ℂˣ // IsPrimitiveRoot A (4 * 3)}) (γ : FundamentalGroup ℂ 0),
        (ColouredClass.image (surfaceGroupHom o 0 3 A γ 0) (.of o 0 (A : ℂˣ) 0 K) =
            -(ColouredClass.of o 0 (A : ℂˣ) 0 ∅).val ∧
          ColouredClass.image (surfaceGroupHom o 0 3 A γ 0) (.of o 0 (A : ℂˣ) 0 K) ≠ 0) ∧
        ColouredClass.image (surfaceGroupHom o 0 3 A γ 1) (.of o 0 (A : ℂˣ) 1 K) =
            (ColouredClass.of o 0 (A : ℂˣ) 1 ∅).val ∧
          ColouredClass.image (surfaceGroupHom o 0 3 A γ 1) (.of o 0 (A : ℂˣ) 1 K) ≠ 0 :=
  exists_band_surfaceGroupRep_plane_level_three o

/-- **Not trivial at level `3`.**  On the torus with one hole, at every primitive twelfth root of
unity, the factor of the colour `1` of the homomorphism does not send the class of the loop once
along the longitude to the identity. -/
theorem surfaceGroupHom_holedTorus_ne_one (A : {A : ℂˣ // IsPrimitiveRoot A (4 * 3)}) :
    surfaceGroupHom (Surface.torusOrientation.restrictOpens TorusPush.holedTorus)
        TorusPush.basePoint 3 A
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk TorusPush.longitude)) 1 ≠ 1 :=
  (surfaceGroupRep_holedTorus_ne_one A).1

/-- **Value on classes of framed links.**  Let `F` be a smooth isotopy of `S` from the identity
along which the base point runs through a loop `q`.  Then every factor of the image of the class
of `q` sends the class of a framed link `L` to the class of any framed link whose shadow is the
image of the shadow of `L` under `F 1 × id`. -/
theorem surfaceGroupHom_mk_of_isotopy {F : ℝ → S ≃ₜ S} (hF : ∀ t, F t ∈ Surface.diffeoGroup o ∅)
    (hFs : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × S => F p.1 p.2)) (hF0 : F 0 = 1)
    {q : Path x₀ x₀} (hq : ∀ t : unitInterval, q t = F t x₀)
    {L L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured ({x₀} : Set S) × ℝ)}
    (h : shadow L' = Prod.map (F 1) id '' shadow L) :
    ∀ i, surfaceGroupHom o x₀ r A (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) i
        (OperatorSpace.mk _ _ _ _ _ L) = OperatorSpace.mk _ _ _ _ _ L' :=
  surfaceGroupRep_mk_of_isotopy o x₀ r A hF hFs hF0 hq h

/-- **The link with `QuantumRep.surfaceGroupRep`.**  The homomorphism sends every class of the
fundamental group to the family of operators that `QuantumRep.surfaceGroupRep` gives. -/
theorem surfaceGroupHom_apply (γ : FundamentalGroup S x₀) :
    surfaceGroupHom o x₀ r A γ = surfaceGroupRep o x₀ r A γ :=
  rfl

/-- **The definition in the source's form.**  The factor at the colour `i` is the restriction,
along the point-pushing homomorphism `π₁(S, x₀) → Mod(S, x₀)`, of the quantum representation of
the mapping class group of `S` with the marked point `x₀` of colour `i`. -/
theorem eval_comp_surfaceGroupHom (i : Fin (r - 1)) :
    (Pi.evalMonoidHom _ i).comp (surfaceGroupHom o x₀ r A) =
      (repHom o {x₀} A 0 (fun _ => (i : ℕ))
        (preservesColours_of_forall_eq (fun _ _ _ _ => rfl))).comp
        (Surface.Mod.pointPushHom o x₀ BoundarylessManifold.isInteriorPoint) :=
  rfl

/-- **The level.**  At level `p = 2 r` the parameter is a primitive `4 r`-th root of unity, and
the scalars of the colours of the base point in the `r - 1` factors are pairwise distinct. -/
theorem injective_peripheralValue_surfaceGroupHom (γ : FundamentalGroup S x₀) :
    Function.Injective fun i =>
      peripheralValue ((A : ℂˣ) : ℂ) (baseColour (surfaceGroupHom o x₀ r A γ i)) :=
  fun i j h =>
    have hA : IsPrimitiveRoot ((A : ℂˣ) : ℂ) (4 * r) := IsPrimitiveRoot.coe_units_iff.mpr A.2
    have hi : (i : ℕ) ∈ (colours r : Set ℕ) := Finset.mem_coe.2 (Finset.mem_range.2 i.2)
    have hj : (j : ℕ) ∈ (colours r : Set ℕ) := Finset.mem_coe.2 (Finset.mem_range.2 j.2)
    Fin.ext (peripheralValue_injOn_colours hA hi hj h)

/-- **The colours of the factors.**  The colours of the base point in the factors at level `r`
are `0, …, r - 2`: the colours `1, …, r - 1` of the source lowered by one. -/
theorem image_baseColour_surfaceGroupHom (γ : FundamentalGroup S x₀) :
    Finset.image (fun i => baseColour (surfaceGroupHom o x₀ r A γ i)) Finset.univ = colours r := by
  ext n
  rw [Finset.mem_image, colours, Finset.mem_range]
  constructor
  · rintro ⟨i, -, rfl⟩
    exact i.2
  · intro hn
    exact ⟨⟨n, hn⟩, Finset.mem_univ _, rfl⟩

/-- **The factor of index `i`** is that of the colour `i` of the base point: the source's
`ρ_{p,n}` for `n = i + 1`. -/
theorem baseColour_surfaceGroupHom (γ : FundamentalGroup S x₀) (i : Fin (r - 1)) :
    baseColour (surfaceGroupHom o x₀ r A γ i) = i :=
  rfl

/-- **Operators that are no scalars.**  At level `3` on the standard surface of genus `g ≥ 2`
there are two bands such that, for every class, the images of the empty link and of the two bands
in the factor of the colour `0` are linearly independent, that of the first band being no
multiple of the empty link. -/
theorem exists_linearIndependent_surfaceGroupHom_standard (g : ℕ) (hg : 2 ≤ g)
    (A : {A : ℂˣ // IsPrimitiveRoot A (4 * 3)}) :
    ∃ K₁ K₂ : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
        (punctured ({Surface.PointPush.standardBase g hg} : Set ↥(Surface.standard g)) × ℝ),
      ∀ γ : FundamentalGroup ↥(Surface.standard g) (Surface.PointPush.standardBase g hg),
        LinearIndependent ℂ (surfaceGroupHom (Surface.standardOrientation g)
          (Surface.PointPush.standardBase g hg) 3 A γ 0 ∘
            ![OperatorSpace.mk _ _ _ _ _ ∅, OperatorSpace.mk _ _ _ _ _ K₁,
              OperatorSpace.mk _ _ _ _ _ K₂]) ∧
        ∀ c : ℂ, surfaceGroupHom (Surface.standardOrientation g)
            (Surface.PointPush.standardBase g hg) 3 A γ 0 (OperatorSpace.mk _ _ _ _ _ K₁) ≠
              c • OperatorSpace.mk _ _ _ _ _ ∅ :=
  exists_linearIndependent_surfaceGroupRep_standard g hg A

/-- **All endomorphisms of the space of the torus.**  At level `3` the space on which the factor
of the colour `0` acts on the torus maps onto the `2 × 2` matrices, every image sending the empty
link to a class over the identity matrix: the factor takes its values in automorphisms of the
space of all operators. -/
theorem exists_surjective_surfaceGroupHom_torus_matrix
    (A : {A : ℂˣ // IsPrimitiveRoot A (4 * 3)}) :
    ∃ (x₀ : Circle × Circle) (Φ : OperatorSpace Surface.torusOrientation {x₀} (A : ℂˣ) 0
        (fun _ => ((0 : Fin (3 - 1)) : ℕ)) →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ),
      Function.Surjective Φ ∧
      (∀ γ : FundamentalGroup (Circle × Circle) x₀,
        Φ (surfaceGroupHom Surface.torusOrientation x₀ 3 A γ 0
          (OperatorSpace.mk _ _ _ _ _ ∅)) = 1) ∧
      4 ≤ Module.finrank ℂ (OperatorSpace Surface.torusOrientation {x₀} (A : ℂˣ) 0
        (fun _ => ((0 : Fin (3 - 1)) : ℕ))) :=
  exists_surjective_surfaceGroupRep_torus_matrix A

/-- **Outside the surfaces.**  On a manifold without boundary whose dimension is not two the
homomorphism is trivial. -/
theorem surfaceGroupHom_eq_one_of_finrank_ne_two (h : Module.finrank ℝ E ≠ 2)
    (γ : FundamentalGroup S x₀) : surfaceGroupHom o x₀ r A γ = 1 :=
  surfaceGroupRep_eq_one_of_finrank_ne_two o x₀ r A h γ

/-- **The parameters of level `3`.**  On the closed surface of genus two at level `3`, that is
`p = 6`, the parameter of the homomorphism ranges over the primitive twelfth roots of unity:
`12 = 2 p`. -/
theorem rootOrder_surfaceGroupHom_level_three :
    rootOrder (surfaceGroupHom (Surface.standardOrientation 2)
      (Surface.PointPush.standardBase 2 le_rfl) 3) = 12 := by
  decide

/-- On the closed surface of genus two, at level `3` and at the primitive twelfth root of unity
`exp (2 π i / 12)`, the product has two factors: those of the colours `0` and `1`, the source's
colours `1` and `2`. -/
theorem image_baseColour_surfaceGroupHom_genus_two :
    Finset.image
        (fun i => baseColour (surfaceGroupHom (Surface.standardOrientation 2)
          (Surface.PointPush.standardBase 2 le_rfl) 3 (expRoot (4 * 3)) 1 i))
        Finset.univ = colours 3 := by
  decide

/-- On the closed surface of genus two at level `3` the first factor is that of the colour `0`,
the trivial colour, the source's `n = 1`. -/
theorem baseColour_surfaceGroupHom_genus_two :
    baseColour (surfaceGroupHom (Surface.standardOrientation 2)
      (Surface.PointPush.standardBase 2 le_rfl) 3 (expRoot (4 * 3)) 1 0) = 0 := by
  decide

/-- The homomorphism sends powers to powers. -/
theorem surfaceGroupHom_zpow (γ : FundamentalGroup S x₀) (k : ℤ) :
    surfaceGroupHom o x₀ r A (γ ^ k) = surfaceGroupHom o x₀ r A γ ^ k :=
  map_zpow _ γ k

/-- Conjugate classes are sent to elements of finite order together. -/
theorem isOfFinOrder_surfaceGroupHom_conj_iff (γ δ : FundamentalGroup S x₀) :
    IsOfFinOrder (surfaceGroupHom o x₀ r A (δ * γ * δ⁻¹)) ↔
      IsOfFinOrder (surfaceGroupHom o x₀ r A γ) := by
  rw [map_mul, map_mul, map_inv]
  have hc : IsConj (surfaceGroupHom o x₀ r A γ)
      (surfaceGroupHom o x₀ r A δ * surfaceGroupHom o x₀ r A γ *
        (surfaceGroupHom o x₀ r A δ)⁻¹) :=
    isConj_iff.2 ⟨_, rfl⟩
  exact ⟨hc.symm.isOfFinOrder, hc.isOfFinOrder⟩

/-- If a class is sent to an element of finite order, so are its powers: the conjecture of
Andersen, Masbaum and Ueno for surface groups therefore leaves out the powers of the classes
known to have finite order. -/
theorem isOfFinOrder_surfaceGroupHom_zpow {s : FundamentalGroup S x₀}
    (h : IsOfFinOrder (surfaceGroupHom o x₀ r A s)) (k : ℤ) :
    IsOfFinOrder (surfaceGroupHom o x₀ r A (s ^ k)) := by
  rw [map_zpow]
  exact h.zpow

/-- For `r ≤ 1` there are no colours, the product of the automorphism groups is trivial and
every image has finite order. -/
theorem isOfFinOrder_surfaceGroupHom_of_le_one (hr : r ≤ 1) (γ : FundamentalGroup S x₀) :
    IsOfFinOrder (surfaceGroupHom o x₀ r A γ) :=
  isOfFinOrder_surfaceGroupRep_of_le_one o x₀ r A hr γ

/-- On the torus every point push is trivial, so the homomorphism is trivial: every class lies
in its kernel.  The torus has Euler characteristic zero, outside the range of the source. -/
theorem ker_surfaceGroupHom_torus (x₀ : Circle × Circle) (r : ℕ)
    (A : {A : ℂˣ // IsPrimitiveRoot A (4 * r)}) :
    (surfaceGroupHom Surface.torusOrientation x₀ r A).ker = ⊤ :=
  (Subgroup.eq_top_iff' _).2 fun γ => surfaceGroupRep_torus x₀ r A γ

end QuantumRep.SurfaceGroupHomSanity
