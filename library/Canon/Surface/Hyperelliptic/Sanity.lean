/-
Tests for the hyperelliptic involution.
-/
import Canon.Surface.Hyperelliptic
import Canon.Lemmas.Surface.StandardHalfTurn
import Canon.Lemmas.Surface.StandardHalfTurnClass
import Canon.Lemmas.Surface.StandardSpin
import Canon.Lemmas.Surface.FlatTorusClass
import Canon.Lemmas.Surface.FlatTorusIsotopy
import Canon.Lemmas.Surface.FlatTorusNegTwist
import Canon.Lemmas.Surface.ClosedSurfaceInvolution
import Canon.Lemmas.Surface.GenusTwoHoleTwist
import Canon.Surface.Basic.Witnesses.TorusNotSphere

/-!
# Tests for `Surface.IsHyperellipticInvolution`

* The source's form: on a closed oriented surface of genus two a mapping class is a
  hyperelliptic involution exactly when it is the class of an orientation-preserving
  diffeomorphism of order two whose fixed points form a set of six points.
* Properties of hyperelliptic diffeomorphisms: they have order two in the diffeomorphism group,
  are not the identity, have finitely many fixed points and at least one, and stay hyperelliptic
  under conjugation by an orientation-preserving diffeomorphism.
* Properties of the mapping class: it squares to the identity, its order divides two, its
  conjugates are hyperelliptic involutions, and the classes of two hyperelliptic diffeomorphisms
  conjugate by a diffeomorphism isotopic to the identity coincide.
* Examples: the half turn `(x, y, z) ↦ (x, -y, -z)` of the standard surface of genus `g` in `ℝ³`,
  with its `2 g + 2` fixed points; in genus two these are the six points `(±1, 0, 0)`,
  `(±1/3, 0, 0)`, `(±2/3, 0, 0)`; its orbit space is a sphere.  In genus one, the elliptic
  involution `q ↦ -q` of the flat torus `ℝ² / ℤ²`, with four fixed points.
* Values: for `g ≥ 1` the class of the half turn has order two; in genus zero it is the identity.
  The class of the elliptic involution of the flat torus is the image of the matrix `-1` of
  `SL(2, ℤ)`; it has order two and commutes with the classes of all linear diffeomorphisms.
* Non-examples among diffeomorphisms: the identity; the half turn `(x, y, z) ↦ (-x, -y, z)` of
  the standard surface, an orientation-preserving involution with only two fixed points in genus
  two; the quarter turn of the sphere, which has two fixed points but is not an involution.
* Non-examples among mapping classes: the classes of the Dehn twist `[x] ↦ [(x₀ + x₁, x₁)]` and
  of the quarter turn `[x] ↦ [(-x₁, x₀)]` of the flat torus, whose squares are not trivial; the
  identity class of the flat torus, whose square is trivial.
* Genus one, all at once: every hyperelliptic involution of the flat torus has order exactly
  two, and the class of the linear diffeomorphism of a matrix `A` of `SL(2, ℤ)` is a hyperelliptic
  involution exactly when `A = -1`.  The class of minus the Dehn twist is not one, although its
  linear diffeomorphism has exactly four fixed points: it is not an involution.
* Genus two, a Dehn twist: on the standard surface of genus two the class of the Dehn twist about
  the boundary circle of a hole is not a hyperelliptic involution, because its square is not
  trivial; the class of the half turn commutes with it.
* Every surface: by the classification of surfaces, each closed oriented surface of genus `g` has
  a hyperelliptic diffeomorphism, whose class has order exactly two when `g ≥ 1`; in genus two
  this is the existence that the source attaches to the definition, and there such a class
  commutes with a class that is not a hyperelliptic involution.  On every closed oriented
  surface of genus one the identity class is not a hyperelliptic involution, so that all
  hyperelliptic involutions have order exactly two.
-/

namespace Surface

open scoped Manifold ContDiff
open Hyperelliptic

section General

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {g : ℕ} {Sg : ClosedOriented S g}
  {τ : diffeoGroup Sg.orientation (∅ : Set S)} {c : Mod Sg.orientation (∅ : Set S)}

/-! ### Hyperelliptic diffeomorphisms: first properties -/

/-- Property.  A hyperelliptic diffeomorphism squares to the identity in the group of
orientation-preserving diffeomorphisms. -/
theorem IsHyperellipticDiffeo.mul_self (h : IsHyperellipticDiffeo Sg τ) : τ * τ = 1 := by
  apply Subtype.ext
  ext x
  exact h.1 x

/-- Property.  A hyperelliptic diffeomorphism is its own inverse. -/
theorem IsHyperellipticDiffeo.inv_eq (h : IsHyperellipticDiffeo Sg τ) : τ⁻¹ = τ :=
  inv_eq_of_mul_eq_one_left h.mul_self

/-- Property.  The fixed points of a hyperelliptic diffeomorphism form a finite set. -/
theorem IsHyperellipticDiffeo.finite_fixedPoints (h : IsHyperellipticDiffeo Sg τ) :
    (Function.fixedPoints (τ : S ≃ₜ S)).Finite :=
  Set.finite_of_ncard_pos (by rw [h.2]; omega)

/-- Property.  A hyperelliptic diffeomorphism has a fixed point. -/
theorem IsHyperellipticDiffeo.exists_fixedPoint (h : IsHyperellipticDiffeo Sg τ) :
    ∃ x, (τ : S ≃ₜ S) x = x := by
  have hne : (Function.fixedPoints (τ : S ≃ₜ S)).Nonempty := by
    rw [← Set.ncard_pos h.finite_fixedPoints, h.2]
    omega
  exact hne

/-- A closed oriented surface is an infinite set. -/
theorem ClosedOriented.infinite (Sg : ClosedOriented S g) : Infinite S := by
  obtain ⟨e⟩ := Sg.isOfType.nonempty_homeomorph_standard
  have := infinite_standard g
  exact Infinite.of_injective e.symm e.symm.injective

/-- Non-example.  The identity is not a hyperelliptic diffeomorphism: all points are fixed. -/
theorem not_isHyperellipticDiffeo_one (Sg : ClosedOriented S g) :
    ¬ IsHyperellipticDiffeo Sg 1 := by
  intro h
  have hinf : Infinite S := Sg.infinite
  have huniv : Function.fixedPoints ((1 : diffeoGroup Sg.orientation (∅ : Set S)) : S ≃ₜ S) =
      Set.univ := Set.eq_univ_of_forall fun x => rfl
  have h2 := h.2
  rw [huniv, Set.ncard_univ, Nat.card_eq_zero_of_infinite] at h2
  omega

/-- Property.  A hyperelliptic diffeomorphism is not the identity. -/
theorem IsHyperellipticDiffeo.ne_one (h : IsHyperellipticDiffeo Sg τ) : τ ≠ 1 := by
  rintro rfl
  exact not_isHyperellipticDiffeo_one Sg h

/-- Property.  A hyperelliptic diffeomorphism moves some point. -/
theorem IsHyperellipticDiffeo.exists_apply_ne (h : IsHyperellipticDiffeo Sg τ) :
    ∃ x, (τ : S ≃ₜ S) x ≠ x := by
  by_contra hall
  push Not at hall
  exact h.ne_one (Subtype.ext (Homeomorph.ext hall))

/-- Property.  A hyperelliptic diffeomorphism has order two in the group of
orientation-preserving diffeomorphisms. -/
theorem IsHyperellipticDiffeo.orderOf_eq_two (h : IsHyperellipticDiffeo Sg τ) :
    orderOf τ = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine orderOf_eq_prime ?_ h.ne_one
  rw [pow_two]
  exact h.mul_self

/-- Property.  A diffeomorphism is hyperelliptic exactly when it squares to the identity and its
fixed points are the members of a finite set of `2 g + 2` points. -/
theorem isHyperellipticDiffeo_iff_finset :
    IsHyperellipticDiffeo Sg τ ↔ τ * τ = 1 ∧
      ∃ F : Finset S, F.card = 2 * g + 2 ∧ ∀ x, (τ : S ≃ₜ S) x = x ↔ x ∈ F := by
  constructor
  · intro h
    refine ⟨h.mul_self, h.finite_fixedPoints.toFinset, ?_, fun x => ?_⟩
    · rw [← Set.ncard_eq_toFinset_card _ h.finite_fixedPoints, h.2]
    · rw [Set.Finite.mem_toFinset]
      rfl
  · rintro ⟨hsq, F, hF, hfix⟩
    refine ⟨fun x => ?_, ?_⟩
    · exact congrArg (fun k : diffeoGroup Sg.orientation (∅ : Set S) => (k : S ≃ₜ S) x) hsq
    · have hset : Function.fixedPoints (τ : S ≃ₜ S) = (F : Set S) := by
        ext x
        exact hfix x
      rw [hset, Set.ncard_coe_finset, hF]

/-- Property.  Conjugation by a diffeomorphism `k` carries the fixed points of `τ` to those of
`k τ k⁻¹`. -/
theorem fixedPoints_conj (k τ : diffeoGroup Sg.orientation (∅ : Set S)) :
    Function.fixedPoints ((k * τ * k⁻¹ : diffeoGroup Sg.orientation (∅ : Set S)) : S ≃ₜ S) =
      (k : S ≃ₜ S) '' Function.fixedPoints (τ : S ≃ₜ S) := by
  ext y
  constructor
  · intro hy
    have hy' : (k : S ≃ₜ S) ((τ : S ≃ₜ S) ((k : S ≃ₜ S).symm y)) = y := hy
    refine ⟨(k : S ≃ₜ S).symm y, ?_, (k : S ≃ₜ S).apply_symm_apply y⟩
    exact (k : S ≃ₜ S).injective (hy'.trans ((k : S ≃ₜ S).apply_symm_apply y).symm)
  · rintro ⟨x, hx, rfl⟩
    change (k : S ≃ₜ S) ((τ : S ≃ₜ S) ((k : S ≃ₜ S).symm ((k : S ≃ₜ S) x))) = (k : S ≃ₜ S) x
    rw [(k : S ≃ₜ S).symm_apply_apply, hx]

/-- Property.  The conjugate of a hyperelliptic diffeomorphism by an orientation-preserving
diffeomorphism is hyperelliptic. -/
theorem IsHyperellipticDiffeo.conj (h : IsHyperellipticDiffeo Sg τ)
    (k : diffeoGroup Sg.orientation (∅ : Set S)) : IsHyperellipticDiffeo Sg (k * τ * k⁻¹) := by
  refine ⟨fun x => ?_, ?_⟩
  · have hsq : (k * τ * k⁻¹) * (k * τ * k⁻¹) = 1 := by
      rw [show (k * τ * k⁻¹) * (k * τ * k⁻¹) = k * (τ * τ) * k⁻¹ by group, h.mul_self]
      group
    exact congrArg (fun j : diffeoGroup Sg.orientation (∅ : Set S) => (j : S ≃ₜ S) x) hsq
  · rw [fixedPoints_conj, Set.ncard_image_of_injective _ (k : S ≃ₜ S).injective, h.2]

/-! ### The mapping class: first properties -/

/-- Property.  The class of a hyperelliptic diffeomorphism is a hyperelliptic involution. -/
theorem IsHyperellipticDiffeo.isHyperellipticInvolution_mk (h : IsHyperellipticDiffeo Sg τ) :
    IsHyperellipticInvolution Sg (QuotientGroup.mk τ : Mod Sg.orientation (∅ : Set S)) :=
  ⟨τ, h, rfl⟩

/-- Property.  A hyperelliptic involution squares to the identity in the mapping class group. -/
theorem IsHyperellipticInvolution.mul_self (h : IsHyperellipticInvolution Sg c) : c * c = 1 := by
  obtain ⟨τ, hτ, rfl⟩ := h
  rw [← QuotientGroup.mk_mul, hτ.mul_self]
  rfl

/-- Property.  A hyperelliptic involution is its own inverse in the mapping class group. -/
theorem IsHyperellipticInvolution.inv_eq (h : IsHyperellipticInvolution Sg c) : c⁻¹ = c :=
  inv_eq_of_mul_eq_one_left h.mul_self

/-- Property.  The order of a hyperelliptic involution in the mapping class group divides two. -/
theorem IsHyperellipticInvolution.orderOf_dvd_two (h : IsHyperellipticInvolution Sg c) :
    orderOf c ∣ 2 := by
  apply orderOf_dvd_of_pow_eq_one
  rw [pow_two]
  exact h.mul_self

/-- Property.  The conjugates of a hyperelliptic involution in the mapping class group are
hyperelliptic involutions. -/
theorem IsHyperellipticInvolution.conj (h : IsHyperellipticInvolution Sg c)
    (d : Mod Sg.orientation (∅ : Set S)) : IsHyperellipticInvolution Sg (d * c * d⁻¹) := by
  obtain ⟨τ, hτ, rfl⟩ := h
  obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective d
  exact ⟨k * τ * k⁻¹, hτ.conj k, rfl⟩

/-- Property.  Conjugating a hyperelliptic diffeomorphism by a diffeomorphism isotopic to the
identity does not change its mapping class. -/
theorem IsHyperellipticDiffeo.mk_conj_eq (k : diffeoGroup Sg.orientation (∅ : Set S))
    (hk : (QuotientGroup.mk k : Mod Sg.orientation (∅ : Set S)) = 1) :
    (QuotientGroup.mk (k * τ * k⁻¹) : Mod Sg.orientation (∅ : Set S)) = QuotientGroup.mk τ := by
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hk]
  group

/-- Property.  A central hyperelliptic involution is the only conjugate of itself: every
hyperelliptic diffeomorphism conjugate to one of its representatives has the same class. -/
theorem IsHyperellipticDiffeo.mk_conj_eq_of_mem_center
    (hc : (QuotientGroup.mk τ : Mod Sg.orientation (∅ : Set S)) ∈
      Subgroup.center (Mod Sg.orientation (∅ : Set S)))
    (k : diffeoGroup Sg.orientation (∅ : Set S)) :
    (QuotientGroup.mk (k * τ * k⁻¹) : Mod Sg.orientation (∅ : Set S)) = QuotientGroup.mk τ := by
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
    Subgroup.mem_center_iff.1 hc (QuotientGroup.mk k)]
  group

end General

/-! ### The source's form in genus two -/

section GenusTwo

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]

/-- Property.  On a closed oriented surface of genus two a mapping class is a hyperelliptic
involution exactly when it is the class of an orientation-preserving diffeomorphism that squares
to the identity and whose fixed points are the members of a set of six points. -/
theorem isHyperellipticInvolution_two_iff (Sg : ClosedOriented S 2)
    (c : Mod Sg.orientation (∅ : Set S)) :
    IsHyperellipticInvolution Sg c ↔
      ∃ τ : diffeoGroup Sg.orientation (∅ : Set S), τ * τ = 1 ∧
        (∃ F : Finset S, F.card = 6 ∧ ∀ x, (τ : S ≃ₜ S) x = x ↔ x ∈ F) ∧
        (QuotientGroup.mk τ : Mod Sg.orientation (∅ : Set S)) = c := by
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    obtain ⟨h1, h2⟩ := isHyperellipticDiffeo_iff_finset.1 hτ
    exact ⟨τ, h1, h2, rfl⟩
  · rintro ⟨τ, h1, h2, rfl⟩
    exact ⟨τ, isHyperellipticDiffeo_iff_finset.2 ⟨h1, h2⟩, rfl⟩

end GenusTwo

/-! ### The half turn of the standard surface -/

/-- Example.  The half turn `(x, y, z) ↦ (x, -y, -z)` of the standard surface of genus `g` is a
hyperelliptic diffeomorphism, for every `g`. -/
theorem isHyperellipticDiffeo_standardRot (g : ℕ) :
    IsHyperellipticDiffeo (standardClosedOriented g) (standardRotDiffeo g) :=
  ⟨standardRot_standardRot g, ncard_fixedPoints_standardRot g⟩

/-- Example.  The class of the half turn of the standard surface of genus `g` is a hyperelliptic
involution, for every `g`. -/
theorem isHyperellipticInvolution_mk_standardRot (g : ℕ) :
    IsHyperellipticInvolution (standardClosedOriented g)
      (QuotientGroup.mk (standardRotDiffeo g) :
        Mod (standardClosedOriented g).orientation (∅ : Set (standard g))) :=
  (isHyperellipticDiffeo_standardRot g).isHyperellipticInvolution_mk

/-- Example.  In every genus some closed oriented surface has a hyperelliptic involution. -/
theorem exists_isHyperellipticInvolution_standard (g : ℕ) :
    ∃ c : Mod (standardClosedOriented g).orientation (∅ : Set (standard g)),
      IsHyperellipticInvolution (standardClosedOriented g) c :=
  ⟨_, isHyperellipticInvolution_mk_standardRot g⟩

/-- Value.  In genus two the fixed points of the half turn are the six points `(±1, 0, 0)`,
`(±1/3, 0, 0)` and `(±2/3, 0, 0)` of the first coordinate axis. -/
theorem mem_fixedPoints_standardRot_two (x : standard 2) :
    x ∈ Function.fixedPoints ((standardRotDiffeo 2 :
        diffeoGroup (standardOrientation 2) (∅ : Set (standard 2))) : standard 2 ≃ₜ standard 2) ↔
      (x : EuclideanSpace ℝ (Fin 3)) 1 = 0 ∧ (x : EuclideanSpace ℝ (Fin 3)) 2 = 0 ∧
        (x : EuclideanSpace ℝ (Fin 3)) 0 ∈ ({-1, -2 / 3, -1 / 3, 1 / 3, 2 / 3, 1} : Set ℝ) := by
  have hc0 : standardCentre 2 0 = -1 / 2 := by unfold standardCentre; norm_num
  have hc1 : standardCentre 2 1 = 1 / 2 := by unfold standardCentre; norm_num
  have hr : standardRadius 2 = 1 / 6 := by unfold standardRadius; norm_num
  change x ∈ Function.fixedPoints (standardRot 2) ↔ _
  rw [← range_fixedPoint]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨rfl, rfl, ?_⟩
    change fixedCoord 2 a ∈ _
    rcases a with (a | ⟨i, a⟩)
    · cases a <;> simp [fixedCoord]
    · fin_cases i <;> cases a <;> simp [fixedCoord, hc0, hc1, hr] <;> norm_num
  · rintro ⟨h1, h2, h0⟩
    have key : ∀ a, fixedCoord 2 a = (x : EuclideanSpace ℝ (Fin 3)) 0 →
        x ∈ Set.range (fixedPoint 2) := by
      intro a ha
      refine ⟨a, Subtype.ext ?_⟩
      ext i
      fin_cases i
      · exact ha
      · exact h1.symm
      · exact h2.symm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0
    rcases h0 with h0 | h0 | h0 | h0 | h0 | h0
    · exact key (Sum.inl false) (by simp [fixedCoord, h0])
    · exact key (Sum.inr (0, false)) (by simp [fixedCoord, hc0, hr, h0]; norm_num)
    · exact key (Sum.inr (0, true)) (by simp [fixedCoord, hc0, hr, h0]; norm_num)
    · exact key (Sum.inr (1, false)) (by simp [fixedCoord, hc1, hr, h0]; norm_num)
    · exact key (Sum.inr (1, true)) (by simp [fixedCoord, hc1, hr, h0]; norm_num)
    · exact key (Sum.inl true) (by simp [fixedCoord, h0])

/-- Example.  The standard surface of genus two carries a hyperelliptic diffeomorphism in the
form of the source: an orientation-preserving diffeomorphism whose square is the identity and
which has exactly six fixed points.  Its class is a hyperelliptic involution. -/
theorem exists_isHyperellipticDiffeo_standard_two :
    ∃ τ : diffeoGroup (standardClosedOriented 2).orientation (∅ : Set (standard 2)),
      IsHyperellipticDiffeo (standardClosedOriented 2) τ ∧ τ * τ = 1 ∧
        (Function.fixedPoints (τ : standard 2 ≃ₜ standard 2)).ncard = 6 ∧
          IsHyperellipticInvolution (standardClosedOriented 2)
            (QuotientGroup.mk τ : Mod (standardClosedOriented 2).orientation (∅ : Set (standard 2))) :=
  ⟨standardRotDiffeo 2, isHyperellipticDiffeo_standardRot 2,
    (isHyperellipticDiffeo_standardRot 2).mul_self, ncard_fixedPoints_standardRot 2,
    isHyperellipticInvolution_mk_standardRot 2⟩

/-- Example.  In genus one the half turn is the elliptic involution of the torus: it has exactly
four fixed points, and its class is a hyperelliptic involution. -/
theorem exists_isHyperellipticDiffeo_standard_one :
    ∃ τ : diffeoGroup (standardClosedOriented 1).orientation (∅ : Set (standard 1)),
      IsHyperellipticDiffeo (standardClosedOriented 1) τ ∧
        (Function.fixedPoints (τ : standard 1 ≃ₜ standard 1)).ncard = 4 ∧
          IsHyperellipticInvolution (standardClosedOriented 1)
            (QuotientGroup.mk τ : Mod (standardClosedOriented 1).orientation (∅ : Set (standard 1))) :=
  ⟨standardRotDiffeo 1, isHyperellipticDiffeo_standardRot 1, ncard_fixedPoints_standardRot 1,
    isHyperellipticInvolution_mk_standardRot 1⟩

/-- Property.  The orbit space of the half turn of the standard surface is a sphere: there are a
hyperelliptic diffeomorphism `τ` and a quotient map of the surface onto the unit sphere of `ℝ³`
whose fibres are the orbits of `τ`.  The surface is a double cover of the sphere branched at the
`2 g + 2` fixed points. -/
theorem exists_isQuotientMap_sphere_of_standard (g : ℕ) :
    ∃ τ : diffeoGroup (standardClosedOriented g).orientation (∅ : Set (standard g)),
      IsHyperellipticDiffeo (standardClosedOriented g) τ ∧
        ∃ q : standard g → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          Topology.IsQuotientMap q ∧
            ∀ x y, q x = q y ↔ (y = x ∨ y = (τ : standard g ≃ₜ standard g) x) :=
  ⟨standardRotDiffeo g, isHyperellipticDiffeo_standardRot g, exists_isQuotientMap_standardRot g⟩

/-! ### Values of the mapping class -/

/-- Value.  For `g ≥ 1` the class of the half turn of the standard surface of genus `g` is a
hyperelliptic involution of order exactly two: the half turn is not isotopic to the identity. -/
theorem exists_isHyperellipticInvolution_orderOf_eq_two {g : ℕ} (hg : 1 ≤ g) :
    ∃ c : Mod (standardClosedOriented g).orientation (∅ : Set (standard g)),
      IsHyperellipticInvolution (standardClosedOriented g) c ∧ orderOf c = 2 :=
  ⟨_, isHyperellipticInvolution_mk_standardRot g, orderOf_mk_standardRot hg⟩

/-- Value.  In genus zero the identity class is a hyperelliptic involution: the half turn of the
sphere is isotopic to the identity through rotations. -/
theorem isHyperellipticInvolution_one_standard_zero :
    IsHyperellipticInvolution (standardClosedOriented 0)
      (1 : Mod (standardClosedOriented 0).orientation (∅ : Set (standard 0))) := by
  have h := isHyperellipticInvolution_mk_standardRot 0
  rwa [show (QuotientGroup.mk (standardRotDiffeo 0) :
    Mod (standardClosedOriented 0).orientation (∅ : Set (standard 0))) = 1 from
      mk_standardRot_zero] at h

/-! ### Genus one: the elliptic involution of the flat torus -/

/-- Example.  The map `q ↦ -q` of the flat torus `ℝ² / ℤ²`, the elliptic involution, is a
hyperelliptic diffeomorphism in genus one: its square is the identity and it has exactly four
fixed points. -/
theorem isHyperellipticDiffeo_flatSL_neg_one :
    IsHyperellipticDiffeo flatTorusClosedOriented (flatSL (-1)) := by
  refine ⟨fun q => ?_, ncard_fixedPoints_flatSL_neg_one⟩
  change ((flatSL (-1) : diffeoGroup (Manifold.FlatTorus.orientation 2) ∅) :
    Manifold.FlatTorus 2 ≃ₜ Manifold.FlatTorus 2) (((flatSL (-1) :
      diffeoGroup (Manifold.FlatTorus.orientation 2) ∅) :
        Manifold.FlatTorus 2 ≃ₜ Manifold.FlatTorus 2) q) = q
  rw [flatSL_neg_one_apply, flatSL_neg_one_apply, neg_neg]

/-- Value.  The class of `q ↦ -q`, the image of the matrix `-1` of `SL(2, ℤ)`, is a hyperelliptic
involution of the flat torus, of order exactly two. -/
theorem isHyperellipticInvolution_flatModHom_neg_one :
    IsHyperellipticInvolution flatTorusClosedOriented (flatModHom (-1)) ∧
      orderOf (flatModHom (-1)) = 2 := by
  refine ⟨isHyperellipticDiffeo_flatSL_neg_one.isHyperellipticInvolution_mk, ?_⟩
  rw [orderOf_injective flatModHom flatModHom_injective]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine orderOf_eq_prime (by simp) ?_
  intro h
  have h1 := congrArg (fun A : Matrix.SpecialLinearGroup (Fin 2) ℤ => A.1 0 0) h
  simp at h1

/-- Property.  The elliptic involution commutes with the class of every linear diffeomorphism
`[x] ↦ [A x]` of the flat torus, `A` in `SL(2, ℤ)`. -/
theorem commute_flatModHom_neg_one (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    Commute (flatModHom (-1)) (flatModHom A) := by
  have h : Commute (-1 : Matrix.SpecialLinearGroup (Fin 2) ℤ) A := by
    apply Subtype.ext
    simp
  exact h.map flatModHom

/-- Non-example.  The class of the Dehn twist `[x] ↦ [(x₀ + x₁, x₁)]` of the flat torus is not a
hyperelliptic involution: its square is the class of the matrix with rows `(1, 2)` and `(0, 1)`,
which is not trivial. -/
theorem not_isHyperellipticInvolution_flatModHom_twist :
    ¬ IsHyperellipticInvolution flatTorusClosedOriented (flatModHom Torus.twistMatrix) := by
  intro h
  have h1 : flatModHom Torus.twistMatrix * flatModHom Torus.twistMatrix = 1 := h.mul_self
  rw [← map_mul, ← pow_two] at h1
  exact Torus.twistMatrix_pow_ne_one two_ne_zero
    (flatModHom_injective (h1.trans (map_one flatModHom).symm))

/-- Non-example.  The class of the quarter turn `[x] ↦ [(-x₁, x₀)]` of the flat torus is not a
hyperelliptic involution: its square is the elliptic involution, which is not trivial. -/
theorem not_isHyperellipticInvolution_flatModHom_quarterTurn :
    flatModHom Torus.quarterTurnMatrix * flatModHom Torus.quarterTurnMatrix = flatModHom (-1) ∧
      ¬ IsHyperellipticInvolution flatTorusClosedOriented
        (flatModHom Torus.quarterTurnMatrix) := by
  have hsq : Torus.quarterTurnMatrix * Torus.quarterTurnMatrix = -1 := by
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg,
      Matrix.SpecialLinearGroup.coe_one]
    simp [Torus.quarterTurnMatrix, Matrix.one_fin_two]
  have h1 : flatModHom Torus.quarterTurnMatrix * flatModHom Torus.quarterTurnMatrix =
      flatModHom (-1) := by
    rw [← map_mul, hsq]
  refine ⟨h1, fun h => ?_⟩
  have h2 : flatModHom Torus.quarterTurnMatrix * flatModHom Torus.quarterTurnMatrix = 1 :=
    h.mul_self
  rw [h1] at h2
  have h3 := isHyperellipticInvolution_flatModHom_neg_one.2
  rw [h2, orderOf_one] at h3
  norm_num at h3

/-! ### Genus one: the classes that are hyperelliptic involutions -/

/-- Non-example.  The identity class of the flat torus is not a hyperelliptic involution,
although its square is trivial: an orientation-preserving involution of the torus with four
fixed points is never isotopic to the identity.  (A map homotopic to the identity has Lefschetz
number zero, whereas each isolated fixed point of such an involution has index one.) -/
theorem not_isHyperellipticInvolution_flatTorus_one :
    ¬ IsHyperellipticInvolution flatTorusClosedOriented 1 := by
  rintro ⟨τ, hτ, hc⟩
  have h1 : τ ∈ smoothIsotopicToOne flatTorusClosedOriented.orientation
      (∅ : Set (Manifold.FlatTorus 2)) := (QuotientGroup.eq_one_iff τ).1 hc
  have hempty := fixedPoints_eq_empty_of_mem_smoothIsotopicToOne hτ.1 hτ.finite_fixedPoints h1
  obtain ⟨x, hx⟩ := hτ.exists_fixedPoint
  have hmem : x ∈ Function.fixedPoints (τ : Manifold.FlatTorus 2 ≃ₜ Manifold.FlatTorus 2) := hx
  rw [hempty] at hmem
  exact hmem

/-- Property.  Every hyperelliptic involution of the flat torus has order exactly two in the
mapping class group. -/
theorem IsHyperellipticInvolution.orderOf_eq_two_flatTorus
    {c : Mod flatTorusClosedOriented.orientation (∅ : Set (Manifold.FlatTorus 2))}
    (h : IsHyperellipticInvolution flatTorusClosedOriented c) : orderOf c = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine orderOf_eq_prime (by rw [pow_two]; exact h.mul_self) fun h1 => ?_
  rw [h1] at h
  exact not_isHyperellipticInvolution_flatTorus_one h

/-- Value.  Among the classes of the linear diffeomorphisms `[x] ↦ [A x]` of the flat torus, `A`
in `SL(2, ℤ)`, the hyperelliptic involutions are exactly the class of `-1`. -/
theorem isHyperellipticInvolution_flatModHom_iff (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    IsHyperellipticInvolution flatTorusClosedOriented (flatModHom A) ↔ A = -1 := by
  constructor
  · intro h
    have h1 : flatModHom (A * A) = flatModHom 1 := by
      rw [map_mul, map_one]
      exact h.mul_self
    rcases eq_one_or_eq_neg_one_of_mul_self_eq_one (flatModHom_injective h1) with hA | hA
    · rw [hA, map_one] at h
      exact absurd h not_isHyperellipticInvolution_flatTorus_one
    · exact hA
  · rintro rfl
    exact isHyperellipticInvolution_flatModHom_neg_one.1

/-- Non-example.  The class of minus the Dehn twist of the flat torus is not a hyperelliptic
involution, although its linear diffeomorphism has exactly four fixed points, as many as genus
one asks for: that diffeomorphism is not an involution, and the class is not of order two. -/
theorem not_isHyperellipticInvolution_flatModHom_neg_twist :
    (Function.fixedPoints ((flatSL (-Torus.twistMatrix) :
      diffeoGroup (Manifold.FlatTorus.orientation 2) (∅ : Set (Manifold.FlatTorus 2))) :
        Manifold.FlatTorus 2 ≃ₜ Manifold.FlatTorus 2)).ncard = 2 * 1 + 2 ∧
      ¬ IsHyperellipticInvolution flatTorusClosedOriented (flatModHom (-Torus.twistMatrix)) := by
  rw [← negTwistMatrix_eq_neg]
  exact ⟨ncard_fixedPoints_flatSL_negTwistMatrix, fun h =>
    negTwistMatrix_ne_neg_one ((isHyperellipticInvolution_flatModHom_iff _).1 h)⟩

/-! ### Genus two: the Dehn twist round a hole -/

/-- Non-example.  On the standard surface of genus two, the class of the Dehn twist about the
boundary circle of a hole is not a hyperelliptic involution: its square is not trivial. -/
theorem not_isHyperellipticInvolution_dehnTwist_standard_two :
    (QuotientGroup.mk HoleTwist.twist :
        Mod (standardClosedOriented 2).orientation (∅ : Set (standard 2))) *
      (QuotientGroup.mk HoleTwist.twist :
        Mod (standardClosedOriented 2).orientation (∅ : Set (standard 2))) ≠ 1 ∧
      ¬ IsHyperellipticInvolution (standardClosedOriented 2)
        (QuotientGroup.mk HoleTwist.twist :
          Mod (standardClosedOriented 2).orientation (∅ : Set (standard 2))) :=
  ⟨HoleTwist.mk_twist_mul_mk_twist_ne_one,
    fun h => HoleTwist.mk_twist_mul_mk_twist_ne_one h.mul_self⟩

/-- Property.  On the standard surface of genus two the class of the half turn, a hyperelliptic
involution, commutes with the class of the Dehn twist about the boundary circle of a hole: the
half turn maps the tube round the hole to itself. -/
theorem commute_halfTurn_dehnTwist_standard_two :
    Commute
      (QuotientGroup.mk (standardRotDiffeo 2) :
        Mod (standardClosedOriented 2).orientation (∅ : Set (standard 2)))
      (QuotientGroup.mk HoleTwist.twist :
        Mod (standardClosedOriented 2).orientation (∅ : Set (standard 2))) := by
  have h : (QuotientGroup.mk (HoleTwist.twist * standardRotDiffeo 2) :
      Mod (standardOrientation 2) (∅ : Set (standard 2))) =
        QuotientGroup.mk (standardRotDiffeo 2 * HoleTwist.twist) := by
    rw [HoleTwist.twist_mul_standardRotDiffeo]
  exact h.symm

/-! ### Every closed oriented surface -/

section EverySurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {g : ℕ}

/-- Example.  Every closed oriented surface of genus `g` has a hyperelliptic diffeomorphism: the
half turn of the standard surface, carried over by an orientation-preserving diffeomorphism that
the classification of surfaces provides. -/
theorem exists_isHyperellipticDiffeo (Sg : ClosedOriented S g) :
    ∃ τ : diffeoGroup Sg.orientation (∅ : Set S), IsHyperellipticDiffeo Sg τ := by
  obtain ⟨τ, h1, h2, -⟩ :=
    exists_involutive_ncard_fixedPoints_of_isOfType Sg.orientation Sg.isOfType
  exact ⟨τ, h1, h2⟩

/-- Example.  Every closed oriented surface has a hyperelliptic involution. -/
theorem exists_isHyperellipticInvolution (Sg : ClosedOriented S g) :
    ∃ c : Mod Sg.orientation (∅ : Set S), IsHyperellipticInvolution Sg c := by
  obtain ⟨τ, hτ⟩ := exists_isHyperellipticDiffeo Sg
  exact ⟨_, hτ.isHyperellipticInvolution_mk⟩

/-- Value.  On every closed oriented surface of genus `g ≥ 1` some hyperelliptic involution has
order exactly two in the mapping class group: the carried half turn is not homotopic to the
identity. -/
theorem exists_isHyperellipticInvolution_orderOf_eq_two_of_one_le (Sg : ClosedOriented S g)
    (hg : 1 ≤ g) :
    ∃ c : Mod Sg.orientation (∅ : Set S), IsHyperellipticInvolution Sg c ∧ orderOf c = 2 := by
  obtain ⟨τ, h1, h2, h3⟩ :=
    exists_involutive_ncard_fixedPoints_of_isOfType Sg.orientation Sg.isOfType
  have hτ : IsHyperellipticDiffeo Sg τ := ⟨h1, h2⟩
  refine ⟨_, hτ.isHyperellipticInvolution_mk, ?_⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine orderOf_eq_prime ?_ fun h => ?_
  · rw [pow_two]
    exact hτ.isHyperellipticInvolution_mk.mul_self
  · have h4 : SmoothIsotopicThrough (𝓡 2) (diffeoGroup Sg.orientation ∅) (τ : S ≃ₜ S) 1 :=
      (QuotientGroup.eq_one_iff τ).1 h
    exact h3 hg h4.homotopic

/-- Example, in the source's form.  Every closed oriented surface of genus two has an
orientation-preserving diffeomorphism `τ` with `τ ∘ τ` the identity and exactly six fixed points;
its class is a hyperelliptic involution, of order two in the mapping class group. -/
theorem exists_isHyperellipticInvolution_genus_two (Sg : ClosedOriented S 2) :
    ∃ τ : diffeoGroup Sg.orientation (∅ : Set S), τ * τ = 1 ∧
      (Function.fixedPoints (τ : S ≃ₜ S)).ncard = 6 ∧
        IsHyperellipticInvolution Sg (QuotientGroup.mk τ : Mod Sg.orientation (∅ : Set S)) ∧
          orderOf (QuotientGroup.mk τ : Mod Sg.orientation (∅ : Set S)) = 2 := by
  obtain ⟨τ, h1, h2, h3⟩ :=
    exists_involutive_ncard_fixedPoints_of_isOfType Sg.orientation Sg.isOfType
  have hτ : IsHyperellipticDiffeo Sg τ := ⟨h1, h2⟩
  refine ⟨τ, hτ.mul_self, h2, hτ.isHyperellipticInvolution_mk, ?_⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine orderOf_eq_prime ?_ fun h => ?_
  · rw [pow_two]
    exact hτ.isHyperellipticInvolution_mk.mul_self
  · have h4 : SmoothIsotopicThrough (𝓡 2) (diffeoGroup Sg.orientation ∅) (τ : S ≃ₜ S) 1 :=
      (QuotientGroup.eq_one_iff τ).1 h
    exact h3 (by norm_num) h4.homotopic

/-- Non-example and property.  Every closed oriented surface of genus two has a hyperelliptic
involution `ι` of order two and a mapping class `c` that commutes with `ι` and is not a
hyperelliptic involution, because its square is not trivial: the classes of the half turn and of
the Dehn twist round a hole of the standard surface, carried over by the classification. -/
theorem exists_isHyperellipticInvolution_commute_genus_two (Sg : ClosedOriented S 2) :
    ∃ ι c : Mod Sg.orientation (∅ : Set S), IsHyperellipticInvolution Sg ι ∧ orderOf ι = 2 ∧
      Commute ι c ∧ c * c ≠ 1 ∧ ¬ IsHyperellipticInvolution Sg c := by
  obtain ⟨τ, f, h1, h2, h3, h4, h5⟩ :=
    exists_involutive_commute_of_isOfType_two Sg.orientation Sg.isOfType
  have hτ : IsHyperellipticDiffeo Sg τ := ⟨h1, h2⟩
  have hff : (QuotientGroup.mk f * QuotientGroup.mk f : Mod Sg.orientation (∅ : Set S)) ≠ 1 := by
    intro h
    rw [← QuotientGroup.mk_mul] at h
    have h6 : SmoothIsotopicThrough (𝓡 2) (diffeoGroup Sg.orientation ∅)
        ((f * f : diffeoGroup Sg.orientation (∅ : Set S)) : S ≃ₜ S) 1 :=
      (QuotientGroup.eq_one_iff _).1 h
    exact h5 h6.homotopic
  refine ⟨QuotientGroup.mk τ, QuotientGroup.mk f, hτ.isHyperellipticInvolution_mk, ?_, ?_, hff,
    fun h => hff h.mul_self⟩
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    refine orderOf_eq_prime ?_ fun h => ?_
    · rw [pow_two]
      exact hτ.isHyperellipticInvolution_mk.mul_self
    · have h6 : SmoothIsotopicThrough (𝓡 2) (diffeoGroup Sg.orientation ∅) (τ : S ≃ₜ S) 1 :=
        (QuotientGroup.eq_one_iff τ).1 h
      exact h3 h6.homotopic
  · change (QuotientGroup.mk τ * QuotientGroup.mk f : Mod Sg.orientation (∅ : Set S)) =
      QuotientGroup.mk f * QuotientGroup.mk τ
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, h4]

/-- Non-example.  On no closed oriented surface of genus one is the identity class a
hyperelliptic involution. -/
theorem not_isHyperellipticInvolution_one_of_genus_one (Sg : ClosedOriented S 1) :
    ¬ IsHyperellipticInvolution Sg 1 := by
  rintro ⟨τ, hτ, hc⟩
  have h1 : τ ∈ smoothIsotopicToOne Sg.orientation (∅ : Set S) := (QuotientGroup.eq_one_iff τ).1 hc
  have hempty := fixedPoints_eq_empty_of_isOfType_one Sg.orientation Sg.isOfType hτ.1
    hτ.finite_fixedPoints h1
  obtain ⟨x, hx⟩ := hτ.exists_fixedPoint
  have hmem : x ∈ Function.fixedPoints (τ : S ≃ₜ S) := hx
  rw [hempty] at hmem
  exact hmem

/-- Property.  On a closed oriented surface of genus one every hyperelliptic involution has
order exactly two in the mapping class group. -/
theorem IsHyperellipticInvolution.orderOf_eq_two_of_genus_one {Sg : ClosedOriented S 1}
    {c : Mod Sg.orientation (∅ : Set S)} (h : IsHyperellipticInvolution Sg c) : orderOf c = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine orderOf_eq_prime (by rw [pow_two]; exact h.mul_self) fun h1 => ?_
  rw [h1] at h
  exact not_isHyperellipticInvolution_one_of_genus_one Sg h

end EverySurface

/-! ### Non-examples -/

/-- Non-example.  The identity of the standard surface is not a hyperelliptic diffeomorphism. -/
theorem not_isHyperellipticDiffeo_one_standard (g : ℕ) :
    ¬ IsHyperellipticDiffeo (standardClosedOriented g) 1 :=
  not_isHyperellipticDiffeo_one _

/-- Non-example.  For `g ≥ 1` the half turn `(x, y, z) ↦ (-x, -y, z)` of the standard surface of
genus `g` about the third axis is an orientation-preserving diffeomorphism of order two, but it
is not hyperelliptic: it has at most two fixed points. -/
theorem not_isHyperellipticDiffeo_standardSpin {g : ℕ} (hg : 1 ≤ g) :
    standardSpin g * standardSpin g = 1 ∧
      ¬ IsHyperellipticDiffeo (standardClosedOriented g) (standardSpin g) := by
  refine ⟨Subtype.ext (Homeomorph.ext (standardSpin_standardSpin g)), fun h => ?_⟩
  have h1 := ncard_fixedPoints_standardSpin_le g
  have h2 : (Function.fixedPoints ((standardSpin g :
      diffeoGroup (standardOrientation g) (∅ : Set (standard g))) :
        standard g ≃ₜ standard g)).ncard = 2 * g + 2 := h.2
  omega

/-- Non-example.  In genus two the half turn about the third axis has exactly two fixed points,
not six. -/
theorem ncard_fixedPoints_standardSpin_two_ne :
    (Function.fixedPoints ((standardSpin 2 :
      diffeoGroup (standardOrientation 2) (∅ : Set (standard 2))) :
        standard 2 ≃ₜ standard 2)).ncard = 2 ∧
      ¬ IsHyperellipticDiffeo (standardClosedOriented 2) (standardSpin 2) :=
  ⟨ncard_fixedPoints_standardSpin_two,
    (not_isHyperellipticDiffeo_standardSpin (g := 2) (by norm_num)).2⟩

/-- Non-example.  The quarter turn `(x, y, z) ↦ (x, -z, y)` of the sphere is an
orientation-preserving diffeomorphism with exactly two fixed points, as many as genus zero asks
for, but it is not hyperelliptic: its square is not the identity. -/
theorem not_isHyperellipticDiffeo_quarterTurn :
    (Function.fixedPoints ((quarterTurn :
      diffeoGroup (standardOrientation 0) (∅ : Set (standard 0))) :
        standard 0 ≃ₜ standard 0)).ncard = 2 * 0 + 2 ∧
      ¬ IsHyperellipticDiffeo (standardClosedOriented 0) quarterTurn :=
  ⟨ncard_fixedPoints_quarterTurn, fun h => quarterTurn_quarterTurn_ne (h.1 equatorPoint)⟩

end Surface
