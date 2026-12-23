/-
Tests for the rotation automorphism of the skein algebra of the twice-punctured disc.
-/
import Canon.Skein.TwicePuncturedDisc.Rotation
import Canon.Skein.TwicePuncturedDisc.Generators.Sanity

/-!
# Tests for the rotation automorphism `σ`

The rotation of the disc by `180°` is the homothety of ratio `-1`: it sends the point `p` to
`-p`, it is the half-turn `Skein.TwicePuncturedDisc.halfTurn` of the library of lemmas, it
exchanges the two holes and it is its own inverse, while the homothety of ratio `1` is the
identity.  The tests show that `σ` is the homomorphism of skein modules induced by the thickened
half-turn `(p, t) ↦ (-p, t)`: the image of a framed link under this map is a framed link, and
`σ` sends the class of the link to the class of its image.  On the generators, `σ` exchanges
`x₁` and `x₂` and fixes `y`, as the source says; more generally it exchanges the polynomials
threaded along the loops around the two holes, and it fixes the two figure-eight knots.  It is
an involution, and it is not the identity: for `A + A⁻¹ = 1` and `2 ≠ 0` the elements `x₁` and
`σ(x₁)` are different.  It exchanges the winding characters of the two holes on the generators.
-/

namespace Skein.TwicePuncturedDisc.RotationSanity

open Real Set TopologicalSpace Polynomial
open scoped Manifold ContDiff

variable {R : Type*} [CommRing R] (A : Rˣ)

/-! ### The rotation of the disc -/

/-- The homothety of ratio `c` sends the point `p` to `c • p`. -/
theorem coe_homothety (c : ℝ) (hc : c * c = 1) (p : Opens.interior twicePuncturedDisc) :
    ((homothety c hc p : Opens.interior twicePuncturedDisc) : EuclideanSpace ℝ (Fin 2)) =
      c • (p : EuclideanSpace ℝ (Fin 2)) :=
  rfl

/-- The homothety of ratio `-1`, the rotation by `180°` about the origin, sends the point `p`
to `-p`. -/
theorem coe_homothety_neg_one (h : (-1 : ℝ) * -1 = 1) (p : Opens.interior twicePuncturedDisc) :
    ((homothety (-1) h p : Opens.interior twicePuncturedDisc) : EuclideanSpace ℝ (Fin 2)) =
      -(p : EuclideanSpace ℝ (Fin 2)) :=
  neg_one_smul _ _

/-- The homothety of ratio `-1` is the half-turn of the library of lemmas. -/
theorem homothety_neg_one_eq_halfTurn (h : (-1 : ℝ) * -1 = 1) :
    (homothety (-1) h : Opens.interior twicePuncturedDisc → Opens.interior twicePuncturedDisc) =
      halfTurn :=
  funext fun p => Subtype.ext (coe_homothety_neg_one h p)

/-- The homothety of ratio `1` is the identity. -/
theorem homothety_one (h : (1 : ℝ) * 1 = 1) (p : Opens.interior twicePuncturedDisc) :
    homothety 1 h p = p :=
  Subtype.ext (one_smul _ _)

/-- A homothety of ratio `1` or `-1` is its own inverse. -/
theorem homothety_homothety (c : ℝ) (hc : c * c = 1) (p : Opens.interior twicePuncturedDisc) :
    homothety c hc (homothety c hc p) = p :=
  (homothety c hc).left_inv p

/-- The rotation by `180°` exchanges the two holes of the disc: the distance of the image of a
point to the centre `(2, 0)` of one hole is the distance of the point to the centre `(-2, 0)` of
the other, and conversely. -/
theorem dist_homothety_neg_one (h : (-1 : ℝ) * -1 = 1) (p : Opens.interior twicePuncturedDisc) :
    dist ((homothety (-1) h p : Opens.interior twicePuncturedDisc) : EuclideanSpace ℝ (Fin 2))
        !₂[2, 0] = dist (p : EuclideanSpace ℝ (Fin 2)) !₂[-2, 0] ∧
      dist ((homothety (-1) h p : Opens.interior twicePuncturedDisc) : EuclideanSpace ℝ (Fin 2))
        !₂[-2, 0] = dist (p : EuclideanSpace ℝ (Fin 2)) !₂[2, 0] := by
  rw [coe_homothety_neg_one]
  constructor
  · rw [← dist_neg_neg, neg_neg, neg_euclidean_two]
    norm_num
  · rw [← dist_neg_neg, neg_neg, neg_euclidean_two]
    norm_num

/-- The rotation by `180°` moves the point `(0, 3)` of the disc to the point `(0, -3)`. -/
theorem homothety_neg_one_zero_three (h : (-1 : ℝ) * -1 = 1)
    (h3 : !₂[(0 : ℝ), 3] ∈ Opens.interior twicePuncturedDisc) :
    ((homothety (-1) h ⟨!₂[0, 3], h3⟩ : Opens.interior twicePuncturedDisc) :
      EuclideanSpace ℝ (Fin 2)) = !₂[0, -3] := by
  rw [coe_homothety_neg_one, neg_euclidean_two, neg_zero]

/-- The rotation by `180°` is not the identity of the disc: the point `(0, 3)` lies in the
interior of the disc and is moved. -/
theorem homothety_neg_one_ne_id (h : (-1 : ℝ) * -1 = 1) :
    ∃ p : Opens.interior twicePuncturedDisc, homothety (-1) h p ≠ p := by
  have h3 : !₂[(0 : ℝ), 3] ∈ Opens.interior twicePuncturedDisc :=
    mk_mem_interior_twicePuncturedDisc (by norm_num) (by norm_num) (by norm_num)
  refine ⟨⟨!₂[0, 3], h3⟩, fun e => ?_⟩
  have e' := (homothety_neg_one_zero_three h h3).symm.trans (congrArg Subtype.val e)
  have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) e'
  norm_num at e1

/-! ### The induced map -/

/-- The automorphism `σ` is the homomorphism of skein modules induced by the thickened
half-turn. -/
theorem rotation_apply (x : SkeinAlgebra orientation R A) :
    rotation R A x =
      SkeinModule.map (thickenedOrientation orientation) (thickenedOrientation orientation) R A
        (Prod.map halfTurn id) x := by
  rw [← homothety_neg_one_eq_halfTurn (by norm_num)]
  rfl

/-- The thickened half-turn `(p, t) ↦ (-p, t)` carries framed links to framed links, and `σ`
sends the class of a framed link to the class of its image. -/
theorem rotation_mk (L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)) :
    ∃ L' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ),
      (L' : Set (Opens.interior twicePuncturedDisc × ℝ)) =
          (fun q : Opens.interior twicePuncturedDisc × ℝ => (halfTurn q.1, q.2)) ''
            (L : Set (Opens.interior twicePuncturedDisc × ℝ)) ∧
        rotation R A (SkeinModule.mk (thickenedOrientation orientation) R A L) =
          SkeinModule.mk (thickenedOrientation orientation) R A L' :=
  ⟨L.map (Prod.map halfTurn id),
    FramedLink.coe_map_prodMap_id halfTurn.contMDiff halfTurn.injective preserves_halfTurn L,
    (rotation_apply A _).trans
      (SkeinModule.map_prodMap_id_mk halfTurn.contMDiff halfTurn.injective preserves_halfTurn L)⟩

/-- The thickened half-turn moves the point `(p, t)` to `(-p, t)`: the heights are fixed. -/
theorem coe_halfTurn_fst (q : Opens.interior twicePuncturedDisc × ℝ) :
    (((Prod.map halfTurn id q).1 : Opens.interior twicePuncturedDisc) :
        EuclideanSpace ℝ (Fin 2)) = -(q.1 : EuclideanSpace ℝ (Fin 2)) ∧
      (Prod.map halfTurn id q).2 = q.2 :=
  ⟨rfl, rfl⟩

/-! ### The values on the generators and on threaded loops -/

/-- **The values of `σ` on the generators**: `σ(x₁) = x₂`, `σ(x₂) = x₁` and `σ(y) = y`. -/
theorem rotation_generator :
    rotation R A (generator R A 0) = generator R A 1 ∧
      rotation R A (generator R A 1) = generator R A 0 ∧
      rotation R A (generator R A 2) = generator R A 2 := by
  simp only [rotation_apply]
  exact GeneratorsSanity.map_halfTurn_generator A

/-- The automorphism `σ` exchanges the polynomials threaded along the loops around the two holes
and fixes those threaded along the loop around both: `σ(T_N(x₁)) = T_N(x₂)`,
`σ(T_N(x₂)) = T_N(x₁)` and `σ(T_N(y)) = T_N(y)`. -/
theorem rotation_thread (P : R[X]) :
    rotation R A (threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => P)
        fun _ => firstLoop) =
        threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => P) (fun _ => secondLoop) ∧
      rotation R A (threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => P)
        fun _ => secondLoop) =
        threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => P) (fun _ => firstLoop) ∧
      rotation R A (threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => P)
        fun _ => outerLoop) =
        threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => P) fun _ => outerLoop := by
  simp only [rotation_apply]
  exact ⟨LoopsSanity.map_halfTurn_thread_firstLoop A P,
    LoopsSanity.map_halfTurn_thread_secondLoop A P, LoopsSanity.map_halfTurn_thread_outerLoop A P⟩

/-- The automorphism `σ` fixes the two figure-eight knots `γ` and `γ̄`, whose diagram is carried
to itself by the half-turn, with the same upper branch at the double point; so it fixes every
polynomial threaded along them. -/
theorem rotation_thread_eightLoop (P : R[X]) :
    rotation R A (threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => P)
        fun _ => eightLoop) =
        threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => P) (fun _ => eightLoop) ∧
      rotation R A (threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => P)
        fun _ => eightLoopBar) =
        threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => P) fun _ => eightLoopBar := by
  simp only [rotation_apply]
  exact ⟨LoopsSanity.map_halfTurn_thread_eightLoop A P,
    LoopsSanity.map_halfTurn_thread_eightLoopBar A P⟩

/-! ### An involution different from the identity -/

/-- The automorphism `σ` is an involution, as the half-turn is: `σ (σ x) = x`. -/
theorem rotation_rotation (x : SkeinAlgebra orientation R A) :
    rotation R A (rotation R A x) = x := by
  have h := SkeinModule.map_prodMap_id_comp (R := R) (A := A) halfTurn.contMDiff
    halfTurn.injective preserves_halfTurn halfTurn.contMDiff halfTurn.injective
    preserves_halfTurn
  have hid : (halfTurn : Opens.interior twicePuncturedDisc → Opens.interior twicePuncturedDisc) ∘
      halfTurn = id := funext halfTurn_halfTurn
  rw [hid, Prod.map_id, SkeinModule.map_id] at h
  rw [rotation_apply, rotation_apply]
  exact (LinearMap.congr_fun h x).symm

/-- The inverse of `σ` is `σ`. -/
theorem rotation_symm : (rotation R A).symm = rotation R A := by
  ext x
  rw [AlgEquiv.symm_apply_eq, rotation_rotation]

/-- **The automorphism `σ` is not the identity.**  For `A + A⁻¹ = 1` and `2 ≠ 0` in the ring of
coefficients, as for the complex number `A = 1/2 + (√3/2) i`, the element `σ(x₁) = x₂` is not
`x₁`. -/
theorem rotation_generator_zero_ne (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (h2 : (2 : R) ≠ 0) :
    rotation R A (generator R A 0) ≠ generator R A 0 := by
  rw [(rotation_generator A).1]
  intro h
  exact absurd (GeneratorsSanity.generator_injective A hA h2 h) (by decide)

/-- On the generators, `σ` exchanges the winding characters of the two holes: the character of
the second hole on `σ(x)` is the character of the first hole on `x`, for `x` one of `x₁`, `x₂`,
`y`. -/
theorem windingChar_rotation_generator (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (i : Fin 3) :
    windingChar R A (a := 2) (Or.inl rfl) hA (rotation R A (generator R A i)) =
      windingChar R A (a := -2) (Or.inr rfl) hA (generator R A i) := by
  obtain ⟨⟨a0, a1, a2⟩, b0, b1, b2⟩ := GeneratorsSanity.windingChar_generator A hA
  obtain ⟨r0, r1, r2⟩ := rotation_generator (R := R) A
  fin_cases i
  · exact (congrArg _ r0).trans (b1.trans a0.symm)
  · exact (congrArg _ r1).trans (b0.trans a1.symm)
  · exact (congrArg _ r2).trans (b2.trans a2.symm)

end Skein.TwicePuncturedDisc.RotationSanity
