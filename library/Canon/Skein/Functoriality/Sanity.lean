/-
Tests for the homomorphism of skein modules induced by an embedding.
-/
import Canon.Skein.CurveClass
import Canon.Skein.Functoriality
import Canon.Lemmas.Skein.AlgebraMap
import Canon.Lemmas.Skein.CurveLink
import Canon.Lemmas.Skein.EmptyClass
import Canon.Lemmas.Skein.Functoriality
import Canon.Lemmas.Skein.Mirror
import Canon.Lemmas.Skein.TrivialKnot
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.OrientationPreserves
import Mathlib.Data.ZMod.Basic
import Canon.Lemmas.Skein.CurveClassInterior

/-!
# Tests for `Skein.SkeinModule.map`

* Values: for a smooth injective orientation-preserving map of oriented manifolds the induced map
  sends the class of a framed link to the class of its image, which is again a framed link, and
  the class of the empty link to itself.  It is the only linear map with these values on the
  classes of framed links.
* Functoriality: the identity induces the identity, composites induce composites, isotopic
  embeddings induce the same homomorphism, and an orientation-preserving diffeomorphism induces
  a bijection whose inverse is induced by the inverse diffeomorphism.
* Examples: the inclusion of an open subset sends the class of a framed link of the open subset
  to the class of the same link of the manifold, and every embedding sends the class of the
  trivial framed knot of an oriented coordinate ball to `-(A² + A⁻²)` times the class of the
  empty link.
* Orientation-reversing embeddings: the induced map into the target with the reversed
  orientation, read at `A⁻¹`, sends the class of a framed link to the class of its image.
* Surfaces: the thickening `(x, t) ↦ (f x, t)` of an embedding `f` of oriented surfaces induces
  a homomorphism of skein algebras, which sends the class of a curve to the class of its image;
  the inclusion of an open subsurface is an example.
* The induced homomorphism is not zero: when `A ^ 4 = -1` over a nontrivial ring, the image of
  the class of the empty link is not zero.
* A non-example: a constant map is not an embedding, and it sends every framed link to the empty
  link; when `A ^ 4 = -1` over a nontrivial ring and the source contains an oriented coordinate
  ball, no linear map sends the class of every framed link to the class of its image.  The
  constant map of a manifold with more than one point induces the default value zero, for
  instance the constant map of `ℝ³`.
* The default: a map which is not smooth, injective and orientation-preserving has the value
  zero.  So an orientation-reversing map of a non-empty manifold induces zero into the target
  with its own orientation, although it induces a homomorphism into the target with the reversed
  orientation.
-/

namespace Skein.FunctorialitySanity

open scoped Manifold ContDiff
open Set Function

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*}
  [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {M'' : Type*} [TopologicalSpace M'']
  [ChartedSpace H'' M'']

/-! ### A constant map sends every framed link to the empty link -/

/-- The image of a framed link under a constant map is the empty link: the image of a non-empty
link is a single point, and a band is wider than a point. -/
theorem map_const [IsManifold I' ∞ M'] [T2Space M'] (y₀ : M') (L : FramedLink I M) :
    (L.map (fun _ : M => y₀) : FramedLink I' M') = ∅ := by
  rw [FramedLink.eq_empty_iff]
  by_cases h : ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M'), IsBandFamily I' b ∧
      (fun _ : M => y₀) '' (L : Set M) = bandSet b
  · obtain ⟨n, b, hb, hS⟩ := h
    have hn : n = 0 := by
      by_contra hn
      have h0 : b ⟨0, Nat.pos_of_ne_zero hn⟩ (0, 0) ∈ bandSet b := ⟨_, 0, 0, by norm_num, rfl⟩
      have h1 : b ⟨0, Nat.pos_of_ne_zero hn⟩ (0, 1) ∈ bandSet b := ⟨_, 0, 1, by norm_num, rfl⟩
      rw [← hS] at h0 h1
      obtain ⟨x0, -, e0⟩ := h0
      obtain ⟨x1, -, e1⟩ := h1
      exact zero_ne_one
        (hb.2.2.2.1 _ _ 0 0 0 1 (by norm_num) (by norm_num) (e0.symm.trans e1)).2.1
    unfold FramedLink.map
    rw [FramedLink.coe_ofSet ⟨n, b, hb, hS⟩, hS]
    exact (bandSet_eq_empty_iff b).2 hn
  · unfold FramedLink.map FramedLink.ofSet
    rw [dif_neg h]
    rfl

variable [IsManifold I ∞ M] [IsManifold I' ∞ M'] [IsManifold I'' ∞ M'']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}
  {o'' : Manifold.Orientation I'' M''} {R : Type*} [CommRing R] {A : Rˣ}

/-! ### Values for an orientation-preserving embedding -/

/-- The value on classes: for a smooth injective orientation-preserving map `j`, the induced map
sends the class of a framed link `L` of `M` to the class of the framed link of `M'` whose
underlying set is the image of `L` under `j`. -/
theorem map_mk_of_coe_eq [T2Space M'] {j : M → M'} (hj : ContMDiff I I' ∞ j) (hinj : Injective j)
    (ho : o.Preserves o' j) (L : FramedLink I M) (L' : FramedLink I' M')
    (hL' : (L' : Set M') = j '' (L : Set M)) :
    SkeinModule.map o o' R A j (SkeinModule.mk o R A L) = SkeinModule.mk o' R A L' :=
  SkeinModule.map_mk_of_coe_eq hj hinj ho hL'

/-- For such a map the image of every framed link is a framed link, so the value on classes is
never a default. -/
theorem exists_coe_eq_image [T2Space M'] {j : M → M'} (hj : ContMDiff I I' ∞ j) (hinj : Injective j)
    (ho : o.Preserves o' j) (L : FramedLink I M) :
    ∃ L' : FramedLink I' M', (L' : Set M') = j '' (L : Set M) :=
  ⟨L.map j, FramedLink.coe_map hj hinj ho L⟩

/-- The class of the empty link is sent to the class of the empty link. -/
theorem map_mk_empty [T2Space M'] [T2Space M] {j : M → M'} (hj : ContMDiff I I' ∞ j)
    (hinj : Injective j)
    (ho : o.Preserves o' j) :
    SkeinModule.map o o' R A j (SkeinModule.mk o R A ∅) = SkeinModule.mk o' R A ∅ :=
  SkeinModule.map_mk_of_coe_eq hj hinj ho (by simp)

/-- Uniqueness: for a smooth injective orientation-preserving map `j`, a linear map which sends
the class of every framed link to the class of its image is the induced map. -/
theorem eq_map_of_forall_mk [T2Space M'] {j : M → M'} (hj : ContMDiff I I' ∞ j) (hinj : Injective j)
    (ho : o.Preserves o' j) (φ : SkeinModule o R A →ₗ[R] SkeinModule o' R A)
    (hφ : ∀ L : FramedLink I M,
      φ (SkeinModule.mk o R A L) = SkeinModule.mk o' R A (L.map j)) :
    φ = SkeinModule.map o o' R A j :=
  (SkeinModule.map_eq_of_forall_mk hj hinj ho hφ).symm

/-- For a smooth injective orientation-preserving map, the induced map is the only linear map
sending the class of every framed link to the class of the framed link swept out by its image. -/
theorem eq_map_of_forall_mk_of_coe_eq [T2Space M'] {j : M → M'} (hj : ContMDiff I I' ∞ j)
    (hinj : Injective j) (ho : o.Preserves o' j)
    (φ : SkeinModule o R A →ₗ[R] SkeinModule o' R A)
    (hφ : ∀ (L : FramedLink I M) (L' : FramedLink I' M'), (L' : Set M') = j '' (L : Set M) →
      φ (SkeinModule.mk o R A L) = SkeinModule.mk o' R A L') :
    φ = SkeinModule.map o o' R A j :=
  (SkeinModule.map_eq_of_forall_mk hj hinj ho fun L =>
    hφ L _ (FramedLink.coe_map hj hinj ho L)).symm

/-! ### Functoriality -/

/-- The identity of a manifold induces the identity of its skein module. -/
theorem map_id [T2Space M] : SkeinModule.map o o R A id = LinearMap.id :=
  SkeinModule.map_id

/-- A composite of embeddings induces the composite of the induced homomorphisms. -/
theorem map_comp [T2Space M''] [T2Space M'] {j : M → M'} {k : M' → M''} (hk : ContMDiff I' I'' ∞ k)
    (hkinj : Injective k)
    (hko : o'.Preserves o'' k) (hj : ContMDiff I I' ∞ j) (hinj : Injective j)
    (ho : o.Preserves o' j) (x : SkeinModule o R A) :
    SkeinModule.map o o'' R A (k ∘ j) x =
      SkeinModule.map o' o'' R A k (SkeinModule.map o o' R A j x) := by
  rw [SkeinModule.map_comp hk hkinj hko hj hinj ho]
  rfl

/-- Isotopic embeddings induce the same homomorphism: if `G u` is a smooth family of injective
orientation-preserving maps, then `G 0` and `G 1` induce the same map. -/
theorem map_eq_of_family [T2Space M'] {G : ℝ → M → M'}
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) I' ∞ fun p : ℝ × M => G p.1 p.2)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, Injective (G u))
    (ho : ∀ u ∈ Icc (0 : ℝ) 1, o.Preserves o' (G u)) :
    SkeinModule.map o o' R A (G 0) = SkeinModule.map o o' R A (G 1) :=
  SkeinModule.map_eq_of_family hG hinj ho

/-- An orientation-preserving diffeomorphism induces a bijection of skein modules, and the
inverse bijection is induced by the inverse diffeomorphism. -/
theorem bijective_map_diffeomorph [T2Space M'] [T2Space M] (Φ : M ≃ₘ^∞⟮I, I'⟯ M')
    (ho : o.Preserves o' Φ) :
    Bijective (SkeinModule.map o o' R A Φ) ∧
      ∀ x, SkeinModule.map o' o R A Φ.symm (SkeinModule.map o o' R A Φ x) = x :=
  ⟨(SkeinModule.mapEquiv (R := R) (A := A) Φ ho).bijective,
    (SkeinModule.mapEquiv (R := R) (A := A) Φ ho).symm_apply_apply⟩

/-! ### Examples -/

/-- The inclusion of an open subset `U` of an oriented manifold, with the orientation restricted
to `U`, sends the class of a framed link of `U` to the class of the same link, seen in the
manifold. -/
theorem map_subtype_val_mk [T2Space M] (U : TopologicalSpace.Opens M) (K : FramedLink I U)
    (L : FramedLink I M) (hL : (L : Set M) = Subtype.val '' (K : Set U)) :
    SkeinModule.map (o.restrictOpens U) o R A Subtype.val
        (SkeinModule.mk (o.restrictOpens U) R A K) = SkeinModule.mk o R A L :=
  SkeinModule.map_mk_of_coe_eq contMDiff_subtype_val Subtype.val_injective
    (o.restrictOpens_preserves U) hL

/-- A value.  Let `φ` be an oriented coordinate ball of `M` and `K` the trivial framed knot in
it, the image under `φ` of the standard annulus.  Every smooth injective orientation-preserving
map sends the class of `K` to `-(A² + A⁻²)` times the class of the empty link. -/
theorem map_mk_trivialKnot [T2Space M'] [T2Space M] {j : M → M'} (hj : ContMDiff I I' ∞ j)
    (hinj : Injective j)
    (ho : o.Preserves o' j) {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : IsOrientedBall o φ)
    (K : FramedLink I M)
    (hK : (K : Set M) = bandSet fun _ : Fin 1 => fun p => φ (tiltedBand 0 p)) :
    SkeinModule.map o o' R A j (SkeinModule.mk o R A K) =
      -(((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) • SkeinModule.mk o' R A ∅) := by
  rw [SkeinModule.mk_tiltedBand o R A hφ 0 hK, map_neg, map_smul, map_mk_empty hj hinj ho, sq, sq]

/-! ### Orientation-reversing embeddings -/

/-- An orientation-reversing embedding exchanges `A` and `A⁻¹`.  A smooth injective
orientation-reversing map `j` preserves orientation into `M'` with the reversed orientation, and
the skein module of the reversed `M'` at `A` is the skein module of `M'` at `A⁻¹`, by a linear
equivalence `e` fixing the classes of framed links.  So the induced map, followed by `e`, sends
the class at `A` of a framed link to the class at `A⁻¹` of its image. -/
theorem exists_linearEquiv_map_mk_of_reverses [T2Space M'] {j : M → M'} (hj : ContMDiff I I' ∞ j)
    (hinj : Injective j) (ho : o.Reverses o' j) :
    ∃ e : SkeinModule (-o') R A ≃ₗ[R] SkeinModule o' R A⁻¹,
      (∀ K : FramedLink I' M', e (SkeinModule.mk (-o') R A K) = SkeinModule.mk o' R A⁻¹ K) ∧
        ∀ (L : FramedLink I M) (L' : FramedLink I' M'), (L' : Set M') = j '' (L : Set M) →
          e (SkeinModule.map o (-o') R A j (SkeinModule.mk o R A L)) =
            SkeinModule.mk o' R A⁻¹ L' :=
  ⟨SkeinModule.negEquiv o' R A, SkeinModule.negEquiv_mk o' R A, fun L L' hL' => by
    rw [SkeinModule.map_mk_of_coe_eq hj hinj ho hL']
    exact SkeinModule.negEquiv_mk o' R A L'⟩

/-! ### Surfaces: the homomorphism of skein algebras -/

section Surface

variable {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {J : ModelWithCorners ℝ E₂ H₂}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H₂ F] [IsManifold J ∞ F]
  {E₂' : Type*} [NormedAddCommGroup E₂'] [NormedSpace ℝ E₂'] [FiniteDimensional ℝ E₂']
  {H₂' : Type*} [TopologicalSpace H₂'] {J' : ModelWithCorners ℝ E₂' H₂'}
  {F' : Type*} [TopologicalSpace F'] [ChartedSpace H₂' F'] [IsManifold J' ∞ F']
  {p : Manifold.Orientation J F} {p' : Manifold.Orientation J' F'}

/-- An embedding of oriented surfaces induces a homomorphism of skein algebras.  For a smooth
injective orientation-preserving map `f : F → F'`, the homomorphism of skein modules induced by
the thickened map `(x, t) ↦ (f x, t)` preserves the unit and the products of the skein algebras:
it is the linear map of a homomorphism of algebras. -/
theorem exists_algHom_toLinearMap_eq_map_prodMap [T2Space F'] [T2Space F] {f : F → F'}
    (hf : ContMDiff J J' ∞ f)
    (hinj : Injective f) (ho : p.Preserves p' f) :
    ∃ π : SkeinModule (thickenedOrientation p) R A →ₐ[R] SkeinModule (thickenedOrientation p') R A,
      π.toLinearMap =
        SkeinModule.map (thickenedOrientation p) (thickenedOrientation p') R A (Prod.map f id) :=
  ⟨SkeinAlgebra.mapAlgHom hf hinj ho, rfl⟩

/-- The homomorphism induced by the thickening of an embedding of surfaces sends the class of a
framed link of the thickened surface to the class of its image, a framed link at the same
heights. -/
theorem map_prodMap_mk_of_coe_eq [T2Space F'] [T2Space F] {f : F → F'} (hf : ContMDiff J J' ∞ f)
    (hinj : Injective f)
    (ho : p.Preserves p' f) (L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ))
    (L' : FramedLink (J'.prod 𝓘(ℝ, ℝ)) (F' × ℝ))
    (hL' : (L' : Set (F' × ℝ)) = (fun x : F × ℝ => (f x.1, x.2)) '' (L : Set (F × ℝ))) :
    SkeinModule.map (thickenedOrientation p) (thickenedOrientation p') R A (Prod.map f id)
        (SkeinModule.mk (thickenedOrientation p) R A L) =
      SkeinModule.mk (thickenedOrientation p') R A L' :=
  SkeinModule.map_prodMap_id_mk_of_coe_eq hf hinj ho hL'

/-- The inclusion of an open subsurface `U` of an oriented surface, for instance of a punctured
surface into the surface, induces a homomorphism of skein algebras. -/
theorem exists_algHom_toLinearMap_eq_map_subtype_val [T2Space F] (U : TopologicalSpace.Opens F) :
    ∃ π : SkeinModule (thickenedOrientation (p.restrictOpens U)) R A →ₐ[R]
        SkeinModule (thickenedOrientation p) R A,
      π.toLinearMap =
        SkeinModule.map (thickenedOrientation (p.restrictOpens U)) (thickenedOrientation p) R A
          (Prod.map Subtype.val id) :=
  exists_algHom_toLinearMap_eq_map_prodMap contMDiff_subtype_val Subtype.val_injective
    (p.restrictOpens_preserves U)

/-- The homomorphism induced by the thickening of an embedding `f` of surfaces sends the class of
a system of curves `C`, with its vertical framing, to the class of the image `f '' C`. -/
theorem map_prodMap_curveClass [T2Space F'] [T2Space F] {f : F → F'} (hf : ContMDiff J J' ∞ f)
    (hinj : Injective f)
    (ho : p.Preserves p' f) {C : Set F}
    (hC : ∃ L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      (L : Set (F × ℝ)) = C ×ˢ Set.Icc (-1 : ℝ) 1) :
    SkeinModule.map (thickenedOrientation p) (thickenedOrientation p') R A (Prod.map f id)
        (curveClass p R A C) = curveClass p' R A (f '' C) := by
  have hint := forall_isInteriorPoint_of_exists_framedLink hC
  have hint' : ∀ y ∈ f '' C, J'.IsInteriorPoint y := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨B, hB, -⟩ := ho x
    refine (hf.mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv
      (fun v => ⟨B.symm v, ?_⟩) (hint x hx)
    rw [← hB, LinearEquiv.apply_symm_apply]
  rw [curveClass_of_forall_isInteriorPoint p R A hint,
    curveClass_of_forall_isInteriorPoint p' R A hint']
  exact SkeinAlgebra.map_mk_ofSet_prod p p' R A hf hinj ho hC

end Surface

/-! ### The induced homomorphism is not zero -/

/-- When `A ^ 4 = -1` over a nontrivial ring, the homomorphism induced by a smooth injective
orientation-preserving map does not send the class of the empty link to zero. -/
theorem map_mk_empty_ne_zero [T2Space M'] [T2Space M] [Nontrivial R] (hA : (A : R) ^ 4 = -1)
    {j : M → M'}
    (hj : ContMDiff I I' ∞ j) (hinj : Injective j) (ho : o.Preserves o' j) :
    SkeinModule.map o o' R A j (SkeinModule.mk o R A ∅) ≠ 0 := by
  rw [map_mk_empty hj hinj ho]
  exact SkeinModule.mk_empty_ne_zero o' R A hA

/-- An embedding need not be surjective: the inclusion of any open subset, with the restricted
orientation, does not send the class of the empty link to zero when `A ^ 4 = -1` over a
nontrivial ring. -/
theorem map_subtype_val_mk_empty_ne_zero [T2Space M] [Nontrivial R] (hA : (A : R) ^ 4 = -1)
    (U : TopologicalSpace.Opens M) :
    SkeinModule.map (o.restrictOpens U) o R A Subtype.val
      (SkeinModule.mk (o.restrictOpens U) R A ∅) ≠ 0 :=
  map_mk_empty_ne_zero hA contMDiff_subtype_val Subtype.val_injective
    (o.restrictOpens_preserves U)

/-! ### A map that is not an embedding -/

/-- A constant map induces no homomorphism: when `A ^ 4 = -1` over a nontrivial ring and the
source contains an oriented coordinate ball, no linear map sends the class of every framed link
to the class of its image under a constant map.  (The image is the empty link, and such a linear
map would send the class of the trivial knot, which is zero, to the class of the empty link,
which is not.) -/
theorem not_exists_forall_mk_const [T2Space M'] [T2Space M] [Nontrivial R] (hA : (A : R) ^ 4 = -1)
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : IsOrientedBall o φ) (y₀ : M') :
    ¬ ∃ ψ : SkeinModule o R A →ₗ[R] SkeinModule o' R A, ∀ L : FramedLink I M,
      ψ (SkeinModule.mk o R A L) = SkeinModule.mk o' R A (L.map fun _ : M => y₀) := by
  rintro ⟨ψ, hψ⟩
  let L₀ : FramedLink I M :=
    ⟨bandSet fun _ : Fin 1 => fun p => φ (tiltedBand 0 p), 1, _,
      SkeinModule.isBandFamily_comp_tiltedBand hφ 0, rfl⟩
  have h0 : SkeinModule.mk o R A L₀ = 0 := by
    rw [SkeinModule.mk_tiltedBand o R A hφ 0 (L := L₀) rfl,
      SkeinModule.sq_add_inv_sq_eq_zero hA, zero_smul, neg_zero]
  have h1 := hψ L₀
  rw [h0, map_zero, map_const] at h1
  exact SkeinModule.mk_empty_ne_zero o' R A hA h1.symm

/-- A constant map of a manifold with more than one point is not injective, and it has the
default value, the zero map. -/
theorem map_const_eq_zero [T2Space M'] [Nontrivial M] (y₀ : M') :
    SkeinModule.map o o' R A (fun _ : M => y₀) = 0 := by
  refine SkeinModule.map_eq_zero_of_not fun h => ?_
  obtain ⟨x, y, hxy⟩ := exists_pair_ne M
  exact hxy (h.2.1 rfl)

/-- A value: over the field with two elements at `A = 1`, the constant map of `ℝ³` onto the
origin induces the zero map. -/
theorem map_const_euclidean_eq_zero :
    SkeinModule.map (Manifold.Orientation.euclidean 3) (Manifold.Orientation.euclidean 3)
      (ZMod 2) 1 (fun _ : EuclideanSpace ℝ (Fin 3) => (0 : EuclideanSpace ℝ (Fin 3))) = 0 :=
  map_const_eq_zero 0

/-- In particular the map induced by a constant map does not send the class of the empty link to
itself, in contrast with the map induced by an embedding. -/
theorem map_const_mk_empty_ne [T2Space M'] [T2Space M] [Nontrivial R] [Nontrivial M]
    (hA : (A : R) ^ 4 = -1) (y₀ : M') :
    SkeinModule.map o o' R A (fun _ : M => y₀) (SkeinModule.mk o R A ∅) ≠
      SkeinModule.mk o' R A ∅ := by
  rw [map_const_eq_zero y₀, LinearMap.zero_apply]
  exact (SkeinModule.mk_empty_ne_zero o' R A hA).symm

/-! ### The default -/

/-- A map which is not smooth, injective and orientation-preserving induces the zero map. -/
theorem map_eq_zero_of_not [T2Space M'] {j : M → M'}
    (h : ¬ (ContMDiff I I' ∞ j ∧ Injective j ∧ o.Preserves o' j)) :
    SkeinModule.map o o' R A j = 0 :=
  SkeinModule.map_eq_zero_of_not h

/-- The orientations matter: an orientation-reversing map of a non-empty manifold does not
preserve orientation, so it induces the zero map into the target with its own orientation.
(Into the target with the reversed orientation it induces a homomorphism, see
`exists_linearEquiv_map_mk_of_reverses`.) -/
theorem map_eq_zero_of_reverses [T2Space M'] [Nonempty M] {j : M → M'} (ho : o.Reverses o' j) :
    SkeinModule.map o o' R A j = 0 := by
  refine SkeinModule.map_eq_zero_of_not fun h => ?_
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨B, hB, hBo⟩ := h.2.2 x
  obtain ⟨C, hC, hCo⟩ := ho x
  have hBC : C = B := LinearEquiv.ext fun v => (hC v).trans (hB v).symm
  subst hBC
  rw [hBo] at hCo
  exact Module.Ray.ne_neg_self _ hCo

end

end Skein.FunctorialitySanity
