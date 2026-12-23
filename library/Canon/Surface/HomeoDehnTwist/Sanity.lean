/-
Tests for left-handed Dehn twists in the mapping class group by homeomorphisms.
-/
import Canon.Surface.HomeoDehnTwist
import Canon.Surface.Homeotopy.Sanity
import Canon.Surface.MappingClassGroup.Sanity
import Canon.Surface.PositiveDehnTwist.Sanity
import Canon.Lemmas.Surface.TorusHomeoTwist

/-!
# Tests for `Surface.IsLeftDehnTwist`

* The link with diffeomorphisms: the class of a diffeomorphism which is a positive Dehn twist is
  a left-handed Dehn twist about the same curve (`isLeftDehnTwist_of_isPositiveDehnTwist`).
* Any curve: conjugation by an orientation-preserving homeomorphism `g` carries the twist about
  `c` to the twist about `g '' c` (`isLeftDehnTwist_conj`); the curve is always a simple closed
  curve (`isSimpleClosedCurve_of_isLeftDehnTwist`), so neither the empty set nor a point is one.
* Marked points: the curve misses them (`disjoint_of_isLeftDehnTwist`), so a set through one is no
  such curve, and on the torus with a marked point off `Circle × {1}` this circle has its twist
  (`exists_isLeftDehnTwist_torus_marked`).  The twist fixes each of finitely many marked points
  (`apply_eq_of_isLeftDehnTwist`), so on the torus with two marked points it never exchanges them
  (`apply_eq_of_isLeftDehnTwist_torus_pair`).
* The torus `Circle × Circle` with its product orientation, whatever the straightening
  homeomorphism: among the classes of matrices the left-handed twist about `Circle × {1}` is that
  of `(z, w) ↦ (z * w⁻¹, w)` and no other (`isLeftDehnTwist_torus_iff`), as for
  `Surface.IsPositiveDehnTwist` (`isLeftDehnTwist_torus_iff_isPositiveDehnTwist`); so the
  right-handed twist, the trivial class and the square are none.  About the image of this circle
  under the linear map of `B` it is the class of `B T⁻¹ B⁻¹` and no other
  (`isLeftDehnTwist_torus_image_iff`).
* The handedness on homology: a class `γ` goes to `γ + #(γ, c) c`
  (`mulVec_eq_add_intersection_smul_of_isLeftDehnTwist_torus`), so a curve crossing `c` turns to its
  left; the inverse of a right-handed twist is a left-handed one
  (`isLeftDehnTwist_inv_of_isDehnTwist`).
* Consequences: the twists about `Circle × {1}` and `{1} × Circle` differ and satisfy the braid
  relation (`exists_isLeftDehnTwist_torus_braid`).
-/

namespace Surface.HomeoDehnTwistSanity

open scoped Manifold ContDiff
open Set Surface.TorusShear Surface.PositiveDehnTwistSanity

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {o : Manifold.Orientation I S} {P c : Set S} {φ : HomeoMod o P}

/-- The smooth notion: the class of a diffeomorphism which is the positive Dehn twist about `c`
is a left-handed Dehn twist about `c`. -/
theorem isLeftDehnTwist_of_isPositiveDehnTwist {f : diffeoGroup o P}
    (hf : IsPositiveDehnTwist o P c (QuotientGroup.mk f)) :
    IsLeftDehnTwist o c
      (QuotientGroup.mk (Subgroup.inclusion (diffeoGroup_le_homeoGroup (o := o) P) f)) := by
  refine ⟨1, Subgroup.inclusion (diffeoGroup_le_homeoGroup (o := o) P) f, f, c, rfl, hf,
    image_id c, ?_⟩
  rw [one_mul, inv_one, mul_one]

/-- Sources that twist to the right: the inverse of the right-handed twist `Surface.IsDehnTwist`
about `c` is a left-handed Dehn twist about `c`. -/
theorem isLeftDehnTwist_inv_of_isDehnTwist {f : diffeoGroup o P}
    (hf : IsDehnTwist o P c (QuotientGroup.mk f)) :
    IsLeftDehnTwist o c
      (QuotientGroup.mk (Subgroup.inclusion (diffeoGroup_le_homeoGroup (o := o) P) f))⁻¹ := by
  rw [← QuotientGroup.mk_inv, ← map_inv]
  refine isLeftDehnTwist_of_isPositiveDehnTwist ?_
  rw [isPositiveDehnTwist_iff_isDehnTwist_inv, QuotientGroup.mk_inv, inv_inv]
  exact hf

/-- Naturality: an orientation-preserving homeomorphism `g`, which need not be smooth, carries a
left-handed Dehn twist about `c` to one about `g '' c`, by conjugation. -/
theorem isLeftDehnTwist_conj (h : IsLeftDehnTwist o c φ) (g : homeoGroup o P) :
    IsLeftDehnTwist o ((g : S ≃ₜ S) '' c)
      ((QuotientGroup.mk g : HomeoMod o P) * φ *
        (QuotientGroup.mk g : HomeoMod o P)⁻¹) := by
  obtain ⟨k, f, f', c₀, he, hf, hc, rfl⟩ := h
  refine ⟨g * k, f, f', c₀, he, hf, ?_, ?_⟩
  · rw [← hc, image_image]
    rfl
  · rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
    congr 1

/-- The curve of a left-handed Dehn twist is a simple closed curve. -/
theorem isSimpleClosedCurve_of_isLeftDehnTwist (h : IsLeftDehnTwist o c φ) :
    IsSimpleClosedCurve c := by
  obtain ⟨k, f, f', c₀, -, hf, hc, -⟩ := h
  obtain ⟨γ, hγ, hr⟩ := isSimpleClosedCurve_of_isPositiveDehnTwist hf
  refine ⟨(k : S ≃ₜ S) ∘ γ, (k : S ≃ₜ S).isEmbedding.comp hγ, ?_⟩
  rw [range_comp, hr, hc]

/-- The curve of a left-handed Dehn twist misses the marked points. -/
theorem disjoint_of_isLeftDehnTwist (h : IsLeftDehnTwist o c φ) : Disjoint c P := by
  obtain ⟨k, f, f', c₀, -, hf, hc, -⟩ := h
  have hP : (k : S ≃ₜ S) '' P = P := k.2.2.2
  have h := (disjoint_image_iff (k : S ≃ₜ S).injective).2 (disjoint_of_isPositiveDehnTwist hf)
  rwa [hc, hP] at h

/-- Non-example: a set through a marked point is not the curve of a left-handed Dehn twist. -/
theorem not_isLeftDehnTwist_of_mem {x : S} (hx : x ∈ c) (hxP : x ∈ P) :
    ¬ IsLeftDehnTwist o c φ := fun h =>
  disjoint_left.1 (disjoint_of_isLeftDehnTwist h) hx hxP

/-- Finitely many marked points: every homeomorphism in the class of a left-handed Dehn twist fixes
each of them. -/
theorem apply_eq_of_isLeftDehnTwist (hP : P.Finite) {f : homeoGroup o P}
    (h : IsLeftDehnTwist o c (QuotientGroup.mk f)) {x : S} (hx : x ∈ P) : (f : S ≃ₜ S) x = x := by
  obtain ⟨k, g, g', c₀, he, ⟨e, f₁, -, -, -, hd, -, -, ho, hcl⟩, -, hm⟩ := h
  have hP' : IsTotallyDisconnected P := fun t ht htc =>
    not_nontrivial_iff.1 fun hn => htc.infinite_of_nontrivial hn (hP.subset ht)
  have hk : ∀ y ∈ P, (k : S ≃ₜ S).symm y ∈ P := fun y hy => by
    have h1 : (k : S ≃ₜ S) '' P = P := k.2.2.2
    rw [← h1] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    rwa [Homeomorph.symm_apply_apply]
  have hg : ∀ y ∈ P, (g : S ≃ₜ S) y = y := fun y hy => by
    have h1 := MappingClassGroupSanity.apply_eq_of_smoothIsotopicThrough o hP.isDiscrete
      (Mod.mk_eq_mk_iff.1 (hcl.trans (QuotientGroup.mk_inv _ g').symm)) hy
    rw [ho y fun h2 => disjoint_left.1 hd h2 hy] at h1
    rw [← he]
    exact ((g' : S ≃ₜ S).symm_apply_eq.1 h1.symm).symm
  rw [← HomeotopySanity.apply_eq_of_mk_eq o hP' hm hx]
  change (k : S ≃ₜ S) ((g : S ≃ₜ S) ((k : S ≃ₜ S).symm x)) = x
  rw [hg _ (hk x hx), Homeomorph.apply_symm_apply]

/-- Non-example: the empty set is not the curve of a left-handed Dehn twist. -/
theorem not_isLeftDehnTwist_empty : ¬ IsLeftDehnTwist o ∅ φ := by
  rintro ⟨k, f, f', c₀, -, hf, hc, -⟩
  rw [image_eq_empty] at hc
  subst hc
  exact not_isPositiveDehnTwist_empty _ hf

/-- Non-example: a single point is not the curve of a left-handed Dehn twist. -/
theorem not_isLeftDehnTwist_singleton (x : S) : ¬ IsLeftDehnTwist o {x} φ := by
  rintro ⟨k, f, f', c₀, -, hf, hc, -⟩
  have h0 : c₀ = {(k : S ≃ₜ S).symm x} := by
    rw [← (k : S ≃ₜ S).injective.image_injective.eq_iff, hc, image_singleton,
      Homeomorph.apply_symm_apply]
  subst h0
  exact not_isPositiveDehnTwist_singleton _ _ hf

end General

/-! ### The torus -/

/-- The torus value: the class of `(z, w) ↦ (z * w⁻¹, w)` is a left-handed Dehn twist about every
circle `Circle × {w₀}`. -/
theorem isLeftDehnTwist_torus (w₀ : Circle) :
    IsLeftDehnTwist torusOrientation (range fun z : Circle => (z, w₀))
      (Torus.homeoModHom torusOrientation Torus.twistMatrix⁻¹) :=
  isLeftDehnTwist_of_isPositiveDehnTwist (isPositiveDehnTwist_torus w₀)

/-- The class of `(z, w) ↦ (z, z * w)` is a left-handed Dehn twist about every circle
`{z₀} × Circle`. -/
theorem isLeftDehnTwist_torus_snd (z₀ : Circle) :
    IsLeftDehnTwist torusOrientation (range fun w : Circle => (z₀, w))
      (Torus.homeoModHom torusOrientation (shearMatrixSnd 1)) :=
  isLeftDehnTwist_of_isPositiveDehnTwist (isPositiveDehnTwist_torus_snd z₀)

/-- Marked points: on the torus with the marked point `(1, -1)` the circle `Circle × {1}` has a
left-handed Dehn twist. -/
theorem exists_isLeftDehnTwist_torus_marked :
    ∃ φ : HomeoMod torusOrientation ({((1 : Circle), Circle.exp Real.pi)} : Set (Circle × Circle)),
      IsLeftDehnTwist torusOrientation (range fun z : Circle => (z, (1 : Circle))) φ := by
  obtain ⟨φ, hφ⟩ := DehnTwistSanity.exists_isDehnTwist_torus_marked
  obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective φ⁻¹
  refine ⟨_, isLeftDehnTwist_of_isPositiveDehnTwist (f := f) ?_⟩
  rw [isPositiveDehnTwist_iff_isDehnTwist_inv, hf, inv_inv]
  exact hφ

/-- On the torus with the marked points `(1, 1)` and `(-1, 1)` no left-handed Dehn twist exchanges
them: the twist about a circle off both, followed by `(z, w) ↦ (-z, w)`, is none. -/
theorem apply_eq_of_isLeftDehnTwist_torus_pair {c : Set (Circle × Circle)}
    {f : homeoGroup torusOrientation
      ({(1, 1), (Circle.exp Real.pi, 1)} : Set (Circle × Circle))}
    (h : IsLeftDehnTwist torusOrientation c (QuotientGroup.mk f)) :
    (f : Circle × Circle ≃ₜ Circle × Circle) (1, 1) = (1, 1) :=
  apply_eq_of_isLeftDehnTwist (toFinite _) h (mem_insert _ _)

/-- Handedness: whatever the homeomorphism that straightens the curve, a matrix whose mapping
class is a left-handed Dehn twist about `Circle × {1}` has rows `(1, -1)` and `(0, 1)`. -/
theorem eq_twistMatrix_inv_of_isLeftDehnTwist {A : Matrix.SpecialLinearGroup (Fin 2) ℤ}
    (h : IsLeftDehnTwist torusOrientation (range fun z : Circle => (z, (1 : Circle)))
      (Torus.homeoModHom torusOrientation A)) :
    A = Torus.twistMatrix⁻¹ := by
  obtain ⟨k, f, f', c₀, he, ⟨e, f₁, hemb, hsm, hor, -, hcore, hfe, hfo, hcl⟩, hc, hA⟩ := h
  have hf : f = Subgroup.inclusion (diffeoGroup_le_homeoGroup (o := torusOrientation) ∅) f' :=
    Subtype.ext he.symm
  let i := Subgroup.inclusion (diffeoGroup_le_homeoGroup (o := torusOrientation)
    (∅ : Set (Circle × Circle)))
  have h1 : Torus.homeoModHom torusOrientation A⁻¹ = QuotientGroup.mk (k * i f₁ * k⁻¹) := by
    rw [map_inv, ← hA, ← QuotientGroup.mk_inv, hf]
    have h2 := Torus.mk_inclusion_eq_of_mk_eq (hcl.trans (QuotientGroup.mk_inv _ f').symm)
    rw [map_inv] at h2
    rw [show (k * i f' * k⁻¹)⁻¹ = k * (i f')⁻¹ * k⁻¹ by group, QuotientGroup.mk_mul,
      QuotientGroup.mk_mul, ← h2, QuotientGroup.mk_mul, QuotientGroup.mk_mul]
  have h3 := Torus.homeoModHom_eq_of_homeomorph_twist (h := k) (f := i f₁) (n := 1) hsm
    hemb.injective hor (by rw [hcore]; exact hc) (fun p => by rw [Int.cast_one]; exact hfe p) hfo h1
  have h4 : A⁻¹ = Torus.twistMatrix := Subtype.ext (h3.trans (by simp [Torus.twistMatrix]))
  rw [← h4, inv_inv]

/-- Among the mapping classes of matrices, the left-handed Dehn twist about `Circle × {1}` is the
class of the matrix with rows `(1, -1)` and `(0, 1)` and no other. -/
theorem isLeftDehnTwist_torus_iff (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    IsLeftDehnTwist torusOrientation (range fun z : Circle => (z, (1 : Circle)))
        (Torus.homeoModHom torusOrientation A) ↔
      A = Torus.twistMatrix⁻¹ :=
  ⟨eq_twistMatrix_inv_of_isLeftDehnTwist, fun h => h ▸ isLeftDehnTwist_torus 1⟩

/-- On the classes of matrices the notion gives back the smooth one: allowing homeomorphisms adds
no twist about `Circle × {1}`. -/
theorem isLeftDehnTwist_torus_iff_isPositiveDehnTwist (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    IsLeftDehnTwist torusOrientation (range fun z : Circle => (z, (1 : Circle)))
        (Torus.homeoModHom torusOrientation A) ↔
      IsPositiveDehnTwist torusOrientation ∅ (range fun z : Circle => (z, (1 : Circle)))
        (Torus.modHom torusOrientation A) :=
  (isLeftDehnTwist_torus_iff A).trans (isPositiveDehnTwist_torus_modHom_iff A).symm

/-- The curve and the conjugation together: about the image of `Circle × {1}` under the linear
map of `B` the left-handed twist is the class of `B T⁻¹ B⁻¹`, `T` with rows `(1, 1)`, `(0, 1)`,
and no other class of a matrix. -/
theorem isLeftDehnTwist_torus_image_iff (B A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    IsLeftDehnTwist torusOrientation
        ((Torus.slDiffeo torusOrientation B : Circle × Circle ≃ₜ Circle × Circle) ''
          range fun z : Circle => (z, (1 : Circle)))
        (Torus.homeoModHom torusOrientation A) ↔
      A = B * Torus.twistMatrix⁻¹ * B⁻¹ := by
  constructor
  · intro h
    have h1 := isLeftDehnTwist_conj h (Subgroup.inclusion
      (diffeoGroup_le_homeoGroup (o := torusOrientation) ∅)
      (Torus.slDiffeo torusOrientation B⁻¹))
    rw [← Torus.homeoModHom_apply, ← map_inv, ← map_mul, ← map_mul, image_image] at h1
    have h2 : (fun x => (Torus.slDiffeo torusOrientation B⁻¹ :
        Circle × Circle ≃ₜ Circle × Circle)
        ((Torus.slDiffeo torusOrientation B : Circle × Circle ≃ₜ Circle × Circle) x)) = id := by
      funext x
      rw [map_inv]
      exact Homeomorph.symm_apply_apply _ x
    simp only [Subgroup.coe_inclusion] at h1
    rw [h2, image_id, inv_inv] at h1
    rw [← eq_twistMatrix_inv_of_isLeftDehnTwist h1]
    group
  · rintro rfl
    rw [map_mul, map_mul, map_inv _ B, Torus.homeoModHom_apply _ B]
    exact isLeftDehnTwist_conj (isLeftDehnTwist_torus 1)
      (Subgroup.inclusion (diffeoGroup_le_homeoGroup (o := torusOrientation) ∅)
        (Torus.slDiffeo torusOrientation B))

/-- The action on homology: the left-handed twist about `c = Circle × {1}` sends every class
`γ = (p, q)` to `γ + #(γ, c) • c`, with `#((p, q), (r, s)) = p s - q r`. -/
theorem mulVec_eq_add_intersection_smul_of_isLeftDehnTwist_torus
    (A : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (h : IsLeftDehnTwist torusOrientation (range fun z : Circle => (z, (1 : Circle)))
      (Torus.homeoModHom torusOrientation A)) (p q : ℤ) :
    A.1.mulVec ![p, q] = ![p, q] + Matrix.det !![p, q; 1, 0] • ![1, 0] :=
  mulVec_eq_add_intersection_smul_of_isPositiveDehnTwist_torus A
    ((isLeftDehnTwist_torus_iff_isPositiveDehnTwist A).1 h) p q

/-- Non-example (handedness): the right-handed twist about `Circle × {1}`, the class of
`(z, w) ↦ (z * w, w)`, is not a left-handed Dehn twist about this circle. -/
theorem not_isLeftDehnTwist_torus_twistMatrix :
    ¬ IsLeftDehnTwist torusOrientation (range fun z : Circle => (z, (1 : Circle)))
      (Torus.homeoModHom torusOrientation Torus.twistMatrix) :=
  fun h => absurd ((isLeftDehnTwist_torus_iff _).1 h) (by decide)

/-- Non-example: the trivial class is not a left-handed Dehn twist about `Circle × {1}`. -/
theorem not_isLeftDehnTwist_torus_one :
    ¬ IsLeftDehnTwist torusOrientation (range fun z : Circle => (z, (1 : Circle)))
      (1 : HomeoMod torusOrientation (∅ : Set (Circle × Circle))) := fun h =>
  absurd ((isLeftDehnTwist_torus_iff 1).1 (by rwa [map_one])) (by decide)

/-- Non-example (number of turns): the square of the left-handed twist about `Circle × {1}` is
not one. -/
theorem not_isLeftDehnTwist_torus_sq :
    ¬ IsLeftDehnTwist torusOrientation (range fun z : Circle => (z, (1 : Circle)))
      (Torus.homeoModHom torusOrientation (Torus.twistMatrix⁻¹ * Torus.twistMatrix⁻¹)) :=
  fun h => absurd ((isLeftDehnTwist_torus_iff _).1 h) (by decide)

/-- Non-example (the curve matters): the twist about `{1} × Circle` is not one about
`Circle × {1}`. -/
theorem not_isLeftDehnTwist_torus_snd :
    ¬ IsLeftDehnTwist torusOrientation (range fun z : Circle => (z, (1 : Circle)))
      (Torus.homeoModHom torusOrientation (shearMatrixSnd 1)) :=
  fun h => absurd ((isLeftDehnTwist_torus_iff _).1 h) (by decide)

/-- Non-example: no class of the torus is a twist about the empty set. -/
theorem not_isLeftDehnTwist_torus_empty :
    ∀ φ : HomeoMod torusOrientation (∅ : Set (Circle × Circle)),
      ¬ IsLeftDehnTwist torusOrientation ∅ φ :=
  fun _ => not_isLeftDehnTwist_empty

/-- The braid relation: the left-handed twists about two circles of the torus that cross once
satisfy it and differ. -/
theorem exists_isLeftDehnTwist_torus_braid :
    ∃ α β : HomeoMod torusOrientation (∅ : Set (Circle × Circle)),
      IsLeftDehnTwist torusOrientation (range fun z : Circle => (z, (1 : Circle))) α ∧
      IsLeftDehnTwist torusOrientation (range fun w : Circle => ((1 : Circle), w)) β ∧
      α * β * α = β * α * β ∧ α ≠ β := by
  refine ⟨_, _, isLeftDehnTwist_torus 1, isLeftDehnTwist_torus_snd 1, ?_, fun h => ?_⟩
  · rw [← map_mul, ← map_mul, ← map_mul, ← map_mul]
    exact congrArg _ (by decide)
  · exact not_isLeftDehnTwist_torus_snd (h ▸ isLeftDehnTwist_torus 1)

end Surface.HomeoDehnTwistSanity
